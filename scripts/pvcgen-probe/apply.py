#!/usr/bin/env python3
"""Apply pvcgen replacements found by the probe and variant passes to the ArkLib sources.

Usage: apply.py <repo> <selection.json> [--dry] [--out-dir DIR]

With --out-dir, each edited file is written to DIR/<path with / as __> instead of in place.

selection.json holds a list of edits, one per proof:
  {"file", "decl_line" (1-based), "decl_end" (0-based exclusive, as in the census),
   "from_line" (1-based first replaced line), "tactic" (replacement text, one line), ...}
The lines from `from_line` to the end of the declaration become one line holding `tactic`, at the
indentation of `from_line`. When `from_line` is the line holding `:= by`, the text after `by` is
replaced instead. Each edited file gains `import VCVio.ProgramLogic.Tactics.Unary.Pvcgen` after
its last header import, unless it already imports a module that provides pvcgen.
"""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

IMPORT = "import VCVio.ProgramLogic.Tactics.Unary.Pvcgen"
PROVIDES = re.compile(r"^(public |meta )*import VCVio\.ProgramLogic\.Tactics(\.Unary(\.Pvcgen)?)?\s*$")


def header_end(src):
    """Index of the last import line of the header (before the first command or docstring)."""
    last, depth = None, 0
    for i, l in enumerate(src):
        t = l.strip()
        if depth or t.startswith("/-") and not t.startswith(("/-!", "/--")):
            depth += t.count("/-") - t.count("-/")
            continue
        if not t or t.startswith("--") or t == "module" or t.startswith("prelude"):
            continue
        if re.match(r"^(public |meta )*import\b", t):
            last = i
            continue
        if last == i - 1 and l.startswith((" ", "\t")):
            last = i   # module name continued on the next line
            continue
        break
    return last


def main():
    repo, sel = Path(sys.argv[1]), json.load(open(sys.argv[2]))
    dry = "--dry" in sys.argv
    out_dir = Path(sys.argv[sys.argv.index("--out-dir") + 1]) if "--out-dir" in sys.argv else None
    by_file = defaultdict(list)
    for e in sel:
        by_file[e["file"]].append(e)
    for rel, edits in sorted(by_file.items()):
        path = repo / rel
        src = path.read_text().split("\n")
        for e in sorted(edits, key=lambda e: -e["from_line"]):
            k, end = e["from_line"] - 1, e["decl_end"]
            while end > k + 1 and not src[end - 1].strip():
                end -= 1
            line = src[k]
            m = re.search(r":=\s*by\b", line)
            tac = e["tactic"].split("\n")
            if m:
                ind = len(src[e["decl_line"] - 1]) - len(src[e["decl_line"] - 1].lstrip(" ")) + 2
                if len(tac) == 1 and len(line[: m.end()]) + 1 + len(tac[0]) <= 100:
                    new = [line[: m.end()] + " " + tac[0]]
                else:
                    new = [line[: m.end()]] + [" " * ind + t for t in tac]
            else:
                ind = len(line) - len(line.lstrip(" "))
                new = [" " * ind + t for t in tac]
            src[k:end] = new
        if not any(PROVIDES.match(l) for l in src):
            h = header_end(src)
            src.insert(h + 1, IMPORT)
        if dry:
            print(rel, len(edits))
        elif out_dir:
            out_dir.mkdir(parents=True, exist_ok=True)
            (out_dir / rel.replace("/", "__")).write_text("\n".join(src))
        else:
            path.write_text("\n".join(src))
    print(f"{len(sel)} edits in {len(by_file)} files")


if __name__ == "__main__":
    main()
