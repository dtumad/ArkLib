#!/usr/bin/env python3
"""Compile the edited copies and repair them until each compiles without errors or warnings.

Usage: fixloop.py <repo> <selection.json> <out-selection.json> <edited-dir>

Each round applies the selection to copies in <edited-dir>, compiles every file that changed since
the last round, and maps each message to the edit whose replacement lines contain it:
- an error, or a warning other than an unused simp argument, drops the edit (logged with reason);
- "This simp argument is unused: n" removes n from that edit's lemma list.
Messages outside every edit are reported but change nothing. Stops when a round changes nothing.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from apply import IMPORT, PROVIDES, header_end  # noqa: E402
from choose import wrap  # noqa: E402


def render(e):
    if e.get("lemmas") is not None:
        body = wrap(e["head"], e["lemmas"]) if e["lemmas"] else None
        lines = list(e.get("prefix", [])) + ([body] if body else []) + list(e.get("suffix", ["pvcgen"]))
        return "\n".join(lines)
    return e["tactic"]


def apply_file(src, edits):
    """Edited lines, and for each edit index its 1-based line span in the result."""
    src = list(src)
    spans = {}
    order = sorted(range(len(edits)), key=lambda i: -edits[i]["from_line"])
    for i in order:
        e = edits[i]
        k, end = e["from_line"] - 1, e["decl_end"]
        while end > k + 1 and not src[end - 1].strip():
            end -= 1
        line = src[k]
        m = re.search(r":=\s*by\b", line)
        tac = render(e).split("\n")
        if m:
            ind = len(src[e["decl_line"] - 1]) - len(src[e["decl_line"] - 1].lstrip(" ")) + 2
            if len(tac) == 1 and len(line[: m.end()]) + 1 + len(tac[0]) <= 100:
                new = [line[: m.end()] + " " + tac[0]]
            else:
                new = [line[: m.end()]] + [" " * ind + t for t in tac]
        else:
            ind = len(line) - len(line.lstrip(" "))
            new = [" " * ind + t for t in tac]
        delta = len(new) - (end - k)
        for j in spans:
            spans[j] = (spans[j][0] + delta, spans[j][1] + delta)
        src[k:end] = new
        spans[i] = (e["decl_line"], k + len(new))   # from the declaration's first line
    shift = 0
    if not any(PROVIDES.match(l) for l in src):
        src.insert(header_end(src) + 1, IMPORT)
        shift = 1
    return src, {i: (a + shift, b + shift) for i, (a, b) in spans.items()}


def compile_msgs(repo, path):
    r = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=repo,
                       capture_output=True, text=True)
    out = []
    for l in r.stdout.splitlines():
        if l.startswith("{"):
            m = json.loads(l)
            if m.get("severity") in ("error", "warning"):
                out.append((m["severity"], m["pos"]["line"], m.get("data", "")))
    return out


def main():
    repo, sel = Path(sys.argv[1]), json.load(open(sys.argv[2]))
    out_sel, edited = Path(sys.argv[3]), Path(sys.argv[4])
    edited.mkdir(parents=True, exist_ok=True)
    log = []
    dirty = {e["file"] for e in sel}
    rnd = 0
    while dirty:
        rnd += 1
        changed = set()
        for rel in sorted(dirty):
            idx = [i for i, e in enumerate(sel) if e["file"] == rel and not e.get("dropped")]
            if not idx:
                continue
            edits = [sel[i] for i in idx]
            src = (repo / rel).read_text().split("\n")
            new, spans = apply_file(src, edits)
            path = edited / rel.replace("/", "__")
            path.write_text("\n".join(new))
            for sev, ln, data in compile_msgs(repo, path):
                owner = next((idx[j] for j, (a, b) in spans.items() if a <= ln <= b), None)
                um = re.match(r"This simp argument is unused:\s*(\S+)", data)
                if owner is None:
                    log.append(dict(round=rnd, file=rel, line=ln, sev=sev, outside=True,
                                    msg=data[:200]))
                    continue
                e = sel[owner]
                if um and e.get("lemmas") is not None and um.group(1) in e["lemmas"]:
                    e["lemmas"].remove(um.group(1))
                    changed.add(rel)
                elif not e.get("dropped"):
                    e["dropped"] = f"{sev}: {data[:200]}"
                    log.append(dict(round=rnd, file=rel, name=e["name"], dropped=e["dropped"]))
                    changed.add(rel)
        print(f"round {rnd}: {len(dirty)} files compiled, {len(changed)} changed", flush=True)
        dirty = changed
    for e in sel:
        if e.get("lemmas") is not None and not e.get("dropped"):
            e["tactic"] = render(e)
    out_sel.write_text(json.dumps(sel, indent=1))
    (out_sel.parent / (out_sel.stem + "-log.json")).write_text(json.dumps(log, indent=1))
    kept = [e for e in sel if not e.get("dropped")]
    print(f"kept {len(kept)} of {len(sel)} edits; outside-edit messages "
          f"{sum(1 for x in log if x.get('outside'))}")


if __name__ == "__main__":
    main()
