#!/usr/bin/env python3
"""Join hb.py rows with the lines each rewrite saves. Usage: hb_report.py <repo> <old> <new> <jsonl>"""
import json
import re
import statistics
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from hb import IMPORT, decls, git  # noqa: E402

repo, old_ref, new_ref, path = Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
rows = []
for line in open(path):
    r = json.loads(line)
    if "failure" in r:
        print("FAILED", r["file"], r["failure"])
        continue
    rel = r["file"]
    new_lines = git(repo, "show", f"{new_ref}:{rel}").split("\n")
    diff = git(repo, "diff", "-U0", old_ref, new_ref, "--", rel)
    ds = decls(new_lines)
    saved = {}
    for m in re.finditer(r"^@@ -\d+(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", diff, re.M):
        removed, start, added = int(m.group(1) or 1), int(m.group(2)), int(m.group(3) or 1)
        if added and all(IMPORT.match(new_lines[i - 1]) for i in range(start, start + added)):
            continue
        enc = [k for i, k in ds if i + 1 <= start]
        if enc:
            saved[enc[-1]] = saved.get(enc[-1], 0) + removed - added
    for d in r["decls"]:
        key = (d["kind"], d["name"], d["occ"])
        rows.append(dict(file=rel, name=d["name"] or f'{d["kind"]}#{d["occ"]}', old=d["old_hb"],
                         new=d["new_hb"], saved=saved.get(key, 0),
                         err=len(r["new_errors"]), wall=(r["old_wall"], r["new_wall"])))
rows.sort(key=lambda x: (x["new"] or 0) - (x["old"] or 0))
for x in rows:
    ratio = f'{x["new"] / x["old"]:.1f}x' if x["old"] and x["new"] else "?"
    print(f'{x["saved"]:3d} lines  {x["old"]!s:>6} -> {x["new"]!s:>6} ({ratio:>6})  '
          f'{x["file"].split("/", 1)[1][:58]}  {x["name"][:50]}{"  ERR" if x["err"] else ""}')
ok = [x for x in rows if x["old"] and x["new"]]
print(len(rows), "decls;", "median ratio",
      round(statistics.median(x["new"] / x["old"] for x in ok), 2),
      "; total old", sum(x["old"] for x in ok), "new", sum(x["new"] for x in ok),
      "; lines saved", sum(x["saved"] for x in rows))
