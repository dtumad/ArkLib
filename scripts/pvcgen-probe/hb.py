#!/usr/bin/env python3
"""Count the heartbeats of each declaration a diff rewrites, before and after.

Usage: hb.py <repo> <old-ref> <new-ref> <files.txt> <out.jsonl> [workers]

For each file, finds the top-level declarations that the diff old-ref..new-ref touches (import
lines excluded), wraps each in `#count_heartbeats in` in a copy of both versions, compiles both
copies with `lake env lean --json` from <repo>, and records per declaration the heartbeats (in
thousands, as `maxHeartbeats` counts them) and per file the wall time and errors. Rows already in
out.jsonl are skipped.
"""
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

KW = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|public|unsafe|"
                r"partial|meta)\s+)*(theorem|lemma|def|example|instance|abbrev)\b\s*([^\s:({\[]*)")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s")
USED = re.compile(r"Used (\d+) heartbeats")


def git(repo, *args):
    return subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True,
                          check=True).stdout


def decls(lines):
    """(start line index, key) for each top-level declaration; key = (kind, name, occurrence)."""
    seen, out = {}, []
    for i, l in enumerate(lines):
        m = KW.match(l)
        if m:
            k = (m.group(1), m.group(2))
            seen[k] = seen.get(k, 0) + 1
            out.append((i, (k[0], k[1], seen[k])))
    return out


def command_start(lines, k):
    j = k
    for _ in range(2):
        while j > 0 and re.match(r"^@\[.*\]\s*$", lines[j - 1]):
            j -= 1
        if j > 0 and lines[j - 1].rstrip().endswith("-/"):
            while j > 0 and not lines[j - 1].lstrip().startswith("/--"):
                j -= 1
            j -= 1
    return j


def instrument(text, keys):
    lines = text.split("\n")
    ds = {key: i for i, key in decls(lines)}
    starts = sorted(((command_start(lines, ds[key]), key) for key in keys if key in ds),
                    reverse=True)
    for j, _ in starts:
        lines.insert(j, "#count_heartbeats in")
    last_import = max(i for i, l in enumerate(lines) if IMPORT.match(l))
    lines.insert(last_import + 1, "import Mathlib.Util.CountHeartbeats")
    # 1-based line of each inserted command, after all insertions
    pos, n = {}, 0
    for i, l in enumerate(lines):
        if l == "#count_heartbeats in":
            pos[i + 1] = None
    marks = sorted(pos)
    for line, (_, key) in zip(marks, sorted(starts)):
        pos[line] = key
    return "\n".join(lines), pos


def compile_file(repo, path):
    t0 = time.time()
    r = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=repo,
                       capture_output=True, text=True,
                       env={**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4")})
    wall = time.time() - t0
    msgs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    return wall, msgs


def touched_keys(repo, old_ref, new_ref, rel, new_lines):
    diff = git(repo, "diff", "-U0", old_ref, new_ref, "--", rel)
    ds = decls(new_lines)
    keys = []
    for m in re.finditer(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", diff, re.M):
        start, count = int(m.group(1)), int(m.group(2) or 1)
        span = range(start, start + max(count, 1))
        if count and all(IMPORT.match(new_lines[i - 1]) for i in span if i - 1 < len(new_lines)):
            continue
        enclosing = [key for i, key in ds if i + 1 <= start]
        if enclosing and enclosing[-1] not in keys:
            keys.append(enclosing[-1])
    return keys


def run_one(repo, old_ref, new_ref, rel, tmp):
    old_text = git(repo, "show", f"{old_ref}:{rel}")
    new_text = git(repo, "show", f"{new_ref}:{rel}")
    keys = touched_keys(repo, old_ref, new_ref, rel, new_text.split("\n"))
    row = {"file": rel, "decls": []}
    res = {}
    for tag, text in (("old", old_text), ("new", new_text)):
        inst, pos = instrument(text, keys)
        path = tmp / (rel.replace("/", "__").removesuffix(".lean") + f"__{tag}.lean")
        path.write_text(inst)
        wall, msgs = compile_file(repo, path)
        hb = {}
        for m in msgs:
            u = USED.search(m.get("data", ""))
            if u and m["pos"]["line"] in pos:
                hb[pos[m["pos"]["line"]]] = int(u.group(1))
        res[tag] = hb
        row[tag + "_wall"] = round(wall, 1)
        row[tag + "_errors"] = [f'{m["pos"]["line"]}: {m["data"][:300]}' for m in msgs
                                if m.get("severity") == "error"][:5]
    for key in keys:
        row["decls"].append({"kind": key[0], "name": key[1], "occ": key[2],
                             "old_hb": res["old"].get(key), "new_hb": res["new"].get(key)})
    return row


def main():
    repo, old_ref, new_ref, files, out = (Path(sys.argv[1]), sys.argv[2], sys.argv[3],
                                          sys.argv[4], Path(sys.argv[5]))
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 2
    done = {json.loads(l)["file"] for l in open(out)} if out.exists() else set()
    tmp = Path(__file__).parent / "runs" / "hb"
    tmp.mkdir(parents=True, exist_ok=True)
    todo = [l.strip() for l in open(files) if l.strip() and l.strip() not in done]
    with cf.ThreadPoolExecutor(workers) as ex:
        futs = {ex.submit(run_one, repo, old_ref, new_ref, rel, tmp): rel for rel in todo}
        for f in cf.as_completed(futs):
            try:
                row = f.result()
            except Exception as e:  # noqa: BLE001
                row = {"file": futs[f], "failure": repr(e)[:300]}
            with open(out, "a") as fh:
                fh.write(json.dumps(row) + "\n")
            d = " ".join(f'{x["name"] or x["kind"]}:{x["old_hb"]}->{x["new_hb"]}'
                         for x in row.get("decls", []))
            print(f'{row["file"]}: wall {row.get("old_wall")}->{row.get("new_wall")} '
                  f'err {len(row.get("new_errors", []))} {d}', flush=True)


if __name__ == "__main__":
    main()
