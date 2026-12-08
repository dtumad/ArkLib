#!/usr/bin/env python3
"""For each file, replace each `pvcgen` call with `pvcgen?` in a copy, compile, and print the
route each call suggests. Usage: routes.py <repo> <ref> <files.txt> <out.jsonl> [workers]"""
import concurrent.futures as cf, json, os, re, subprocess, sys
from pathlib import Path
repo, ref, files, out = Path(sys.argv[1]), sys.argv[2], sys.argv[3], Path(sys.argv[4])
workers = int(sys.argv[5]) if len(sys.argv) > 5 else 3
tmp = Path(__file__).parent / "runs" / "route"
def one(rel):
    text = subprocess.run(["git", "show", f"{ref}:{rel}"], cwd=repo, capture_output=True,
                          text=True, check=True).stdout
    new = re.sub(r"(?m)(^\s*(?:all_goals\s+|·\s*)?|;\s*)pvcgen(?=\s*$|\s*\n)", r"\1pvcgen?", text)
    p = tmp / (rel.replace("/", "__"))
    p.write_text(new)
    r = subprocess.run(["lake", "env", "lean", "--json", str(p)], cwd=repo, capture_output=True,
                       text=True, env={**os.environ, "LEAN_NUM_THREADS": "4"})
    msgs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    sug = [(m["pos"]["line"], m["data"].split("Try this:")[-1].strip()[:200]) for m in msgs
           if "Try this" in m.get("data", "") and "pvcgen" in m.get("data", "")]
    errs = [m["data"][:150] for m in msgs if m.get("severity") == "error"]
    return {"file": rel, "calls": new.count("pvcgen?"), "routes": sug, "errors": errs[:3]}
todo = [l.strip() for l in open(files) if l.strip()]
with cf.ThreadPoolExecutor(workers) as ex, open(out, "w") as fh:
    for row in ex.map(one, todo):
        fh.write(json.dumps(row) + "\n"); fh.flush()
        print(row["file"], row["calls"], [s for _, s in row["routes"]], row["errors"][:1], flush=True)
