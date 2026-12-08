#!/usr/bin/env python3
"""Try a tactic in place of each candidate proof of one file, and count heartbeats.

Usage: harness.py <repo> <file> <census.json> <variant> <outdir> [--all]

variant: `orig` keeps every proof; any other name is a key of VARIANTS, whose tactic block
replaces the tactic proof of every candidate in the file. Candidates are the census entries of
<file> with a tactic proof and at least one oracle tag (every tactic proof with --all).

Writes a modified copy to <outdir>/tmp/, runs `lake env lean` on it, and prints one JSON line
per candidate: closed (no error inside its span), the first error, heartbeats from
`#count_heartbeats in`, and the file's wall time.
"""
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

VARIANTS = {
    "pvcgen": ["pvcgen"],
    "intros-pvcgen": ["intros", "pvcgen"],
    "simp-pvcgen": ["simp only [] at *", "pvcgen"],
}
LEAN_OPTS = ["-DautoImplicit=false", "-Dpp.unicode.fun=true"]
MSG = re.compile(r"^(?P<f>[^:\n]+):(?P<l>\d+):(?P<c>\d+): (?P<sev>error|warning|info): ",
                 re.M)
HB = re.compile(r"Used (\d+) heartbeats")


def command_start(lines, s):
    """First line of the command whose declaration keyword is on line s (docstring included)."""
    i = s
    while i > 0 and re.match(r"^(@\[.*\]\s*$|set_option .* in\s*$)", lines[i - 1]):
        i -= 1
    if i > 0 and lines[i - 1].rstrip().endswith("-/"):
        j = i - 1
        while j >= 0 and not lines[j].startswith("/--"):
            if lines[j].startswith("/-") or (j < i - 1 and lines[j].rstrip().endswith("-/")):
                return i
            j -= 1
        if j >= 0:
            i = j
            while i > 0 and re.match(r"^(@\[.*\]\s*$|set_option .* in\s*$)", lines[i - 1]):
                i -= 1
    return i


def main():
    repo, rel, census, variant, outdir = (Path(sys.argv[1]), sys.argv[2], sys.argv[3],
                                          sys.argv[4], Path(sys.argv[5]))
    take_all = "--all" in sys.argv
    cands = [d for d in json.load(open(census))
             if d["file"] == rel and d["tactic"] and (take_all or d["tags"])]
    src = (repo / rel).read_text().split("\n")
    by_start = {d["line"] - 1: d for d in cands}

    out, origin = [], []  # origin[i] = original line index of output line i (or None)
    last_import = max(i for i, l in enumerate(src) if re.match(r"^(public |meta )*import ", l))
    cmd_starts = {command_start(src, s): s for s in by_start}
    i = 0
    while i < len(src):
        if i in cmd_starts:
            out.append("#count_heartbeats in")
            origin.append(("hb", cmd_starts[i]))
        if i in by_start and variant != "orig":
            d = by_start[i]
            span = src[i:d["end"]]
            text = "\n".join(span)
            m = re.search(r":=\s*by\b", text)
            head = text[: m.end()].split("\n")
            for k, l in enumerate(head):
                out.append(l)
                origin.append(("src", i + k))
            for t in VARIANTS[variant]:
                out.append("  " + t)
                origin.append(("body", i))
            i = d["end"]
            continue
        out.append(src[i])
        origin.append(("src", i))
        if i == last_import:
            for imp in ("import VCVio.ProgramLogic.Tactics.Unary.Pvcgen",
                        "import Mathlib.Util.CountHeartbeats"):
                out.append(imp)
                origin.append(("imp", i))
        i += 1

    tmpdir = outdir / "tmp"
    tmpdir.mkdir(parents=True, exist_ok=True)
    tmp = tmpdir / (rel.replace("/", "__").removesuffix(".lean") + f"__{variant}.lean")
    tmp.write_text("\n".join(out))
    t0 = time.time()
    try:
        r = subprocess.run(["lake", "env", "lean", "--json", *LEAN_OPTS, str(tmp)], cwd=repo,
                           capture_output=True, text=True, timeout=int(os.environ.get(
                               "HARNESS_TIMEOUT", "1800")))
        log, rc = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        log, rc = (e.stdout or b"").decode() + "\nTIMEOUT", -9
    wall = time.time() - t0
    (tmpdir / (tmp.name + ".log")).write_text(log)

    # one JSON object per message (`lean --json`)
    msgs = []
    for raw in log.splitlines():
        if not raw.startswith("{"):
            continue
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            continue
        sev = {"information": "info"}.get(m.get("severity"), m.get("severity"))
        msgs.append((m["pos"]["line"] - 1, sev, m.get("data", "")))
    if rc == -9:
        msgs.append((0, "error", "TIMEOUT"))

    # map output line -> candidate start
    owner = {}
    cur = None
    starts_out = {}
    for n, (kind, oi) in enumerate(origin):
        if kind == "hb":
            cur = oi
            starts_out[oi] = n
        elif kind == "src" and cur is not None:
            d = by_start[cur]
            if not (d["line"] - 1 <= oi < d["end"]):
                if oi >= d["end"]:
                    cur = None
        if cur is not None:
            owner[n] = cur
    res = {s: {"errors": [], "hb": None} for s in by_start}
    stray = []
    for ln, sev, body in msgs:
        s = owner.get(ln)
        if s is None:
            if sev == "error":
                stray.append((ln + 1, body[:300]))
            continue
        if sev == "error":
            res[s]["errors"].append(body)
        hb = HB.search(body)
        if sev == "info" and hb and ln == starts_out.get(s):
            res[s]["hb"] = int(hb.group(1))
    for s, d in sorted(by_start.items()):
        e = res[s]["errors"]
        print(json.dumps({
            "file": rel, "line": d["line"], "name": d["name"], "nlines": d["nlines"],
            "tags": d["tags"], "variant": variant, "closed": not e and rc != -9,
            "err": e[0][:2000] if e else None, "hb": res[s]["hb"], "wall": round(wall, 1),
        }))
    print(json.dumps({"file": rel, "variant": variant, "summary": True, "rc": rc,
                      "wall": round(wall, 1), "stray": stray[:20]}))


if __name__ == "__main__":
    main()
