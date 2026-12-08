#!/usr/bin/env python3
"""Copy a declaration ending in `pvcgen` with other finishers in its place and count heartbeats.
Usage: finishers.py <repo> <file> <decl-name> <variant>... ; a variant is a tactic line."""
import json, re, subprocess, sys
from pathlib import Path
repo, rel, name, variants = Path(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4:]
lines = (repo / rel).read_text().split("\n")
k = next(i for i, l in enumerate(lines) if re.match(rf"^(@\[.*\]\s*)?(private\s+)?(theorem|lemma)\s+{re.escape(name)}\b", l))
e = k + 1
while e < len(lines) and (lines[e].startswith(" ") or lines[e] == "" and e + 1 < len(lines) and lines[e + 1].startswith(" ")):
    e += 1
block = lines[k:e]
last = max(i for i, l in enumerate(block) if l.strip().endswith("pvcgen"))
indent = block[last][:len(block[last]) - len(block[last].lstrip())]
out = []
for j, v in enumerate(["pvcgen"] + variants):
    b = block[:]
    b[0] = re.sub(rf"\b{re.escape(name)}\b", f"{name}_v{j}", b[0], count=1)
    b[last] = indent + v
    out += ["#count_heartbeats in"] + [re.sub(r"^@\[[^\]]*\]\s*$", "", x) for x in b] + [""]
new = lines[:e] + [""] + out + lines[e:]
imp = max(i for i, l in enumerate(new) if re.match(r"^(public\s+)?import\s", l))
new.insert(imp + 1, "import Mathlib.Util.CountHeartbeats")
p = repo / ".lake/pvcgen-stress/runs/route" / ("fin__" + rel.replace("/", "__"))
p.write_text("\n".join(new))
r = subprocess.run(["lake", "env", "lean", "--json", str(p)], cwd=repo, capture_output=True, text=True)
msgs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
starts = [i + 1 for i, l in enumerate(new) if l == "#count_heartbeats in"]
for j, v in enumerate(["pvcgen"] + variants):
    s, t = starts[j], (starts[j + 1] if j + 1 < len(starts) else 10**9)
    hb = [m["data"] for m in msgs if m["pos"]["line"] == s and "heartbeats" in m["data"]]
    err = [m["data"][:90].replace("\n", " ") for m in msgs if s <= m["pos"]["line"] < t and m.get("severity") == "error"]
    print(f"{name[:40]:40} {v[:60]:60} {hb[0].split()[1] if hb else '?':>6} {'ERR ' + err[0] if err else ''}")
