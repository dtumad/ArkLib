#!/usr/bin/env python3
"""Write into <repo>'s working tree the old-ref version of each file plus only the hunks of new-ref
that belong to kept declarations (and the import hunk when any declaration of the file is kept).

Usage: select.py <repo> <old-ref> <new-ref> <keep.json>
keep.json maps each file to a list of [kind, name, occ] keys to keep.
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from hb import IMPORT, decls, git  # noqa: E402

repo, old_ref, new_ref = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
keep = json.load(open(sys.argv[4]))
files = git(repo, "diff", "--name-only", old_ref, new_ref).split()
for rel in files:
    old_lines = git(repo, "show", f"{old_ref}:{rel}").split("\n")
    new_lines = git(repo, "show", f"{new_ref}:{rel}").split("\n")
    kept = {tuple(k) for k in keep.get(rel, [])}
    ds = decls(new_lines)
    diff = git(repo, "diff", "-U0", old_ref, new_ref, "--", rel)
    hunks = []
    for m in re.finditer(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", diff, re.M):
        os_, oc = int(m.group(1)), int(m.group(2) or 1) if m.group(2) != "0" else 0
        ns, nc = int(m.group(3)), int(m.group(4) or 1) if m.group(4) != "0" else 0
        if m.group(2) is None:
            oc = 1
        if m.group(4) is None:
            nc = 1
        is_import = nc and all(IMPORT.match(new_lines[i - 1]) for i in range(ns, ns + nc))
        enc = [k for i, k in ds if i + 1 <= ns]
        take = bool(kept) if is_import else (bool(enc) and enc[-1] in kept)
        if take:
            hunks.append((os_, oc, new_lines[ns - 1:ns - 1 + nc]))
    out = old_lines[:]
    for os_, oc, repl in sorted(hunks, reverse=True):
        start = os_ if oc == 0 else os_ - 1  # oc == 0: insertion after line os_
        out[start:start + oc] = repl
    (repo / rel).write_text("\n".join(out))
    print(f"{rel}: {len(hunks)} hunks kept of {diff.count(chr(10) + '@@')}")
