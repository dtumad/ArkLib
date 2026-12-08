#!/usr/bin/env python3
"""Compile each edited file before and after the pvcgen edits and compare the cost.

Usage: timing.py <repo> <files.txt> <out.jsonl> [runs] [--new-dir DIR]

For each file, the version at HEAD and the working-tree version are copied under
runs/timing/ and compiled with `lake env lean`, alternating, `runs` times each (default 2). Records
wall and user CPU seconds and whether the compile reported errors. Rows already in out.jsonl are
skipped.
"""
import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path


def compile_once(repo, path):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.time()
    r = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=repo,
                       capture_output=True, text=True,
                       env={**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4")})
    wall = time.time() - t0
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    errors = [json.loads(l).get("data", "")[:300] for l in r.stdout.splitlines()
              if l.startswith("{") and json.loads(l).get("severity") == "error"]
    warnings = [json.loads(l).get("data", "")[:300] for l in r.stdout.splitlines()
                if l.startswith("{") and json.loads(l).get("severity") == "warning"]
    return dict(wall=round(wall, 2), user=round(after.ru_utime - before.ru_utime, 2),
                errors=errors[:5], warnings=warnings[:10])


def main():
    repo, files, out = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    runs = int(sys.argv[4]) if len(sys.argv) > 4 and sys.argv[4].isdigit() else 2
    new_dir = Path(sys.argv[sys.argv.index("--new-dir") + 1]) if "--new-dir" in sys.argv else None
    done = set()
    if out.exists():
        done = {json.loads(l)["file"] for l in open(out)}
    tmp = Path(__file__).parent / "runs" / "timing"
    tmp.mkdir(parents=True, exist_ok=True)
    for rel in [l.strip() for l in open(files) if l.strip()]:
        if rel in done:
            continue
        stem = rel.replace("/", "__").removesuffix(".lean")
        old, new = tmp / (stem + "__old.lean"), tmp / (stem + "__new.lean")
        old.write_text(subprocess.run(["git", "show", f"HEAD:{rel}"], cwd=repo,
                                      capture_output=True, text=True, check=True).stdout)
        new.write_text((new_dir / rel.replace("/", "__")).read_text() if new_dir
                       else (repo / rel).read_text())
        res = {"old": [], "new": []}
        for _ in range(runs):
            res["old"].append(compile_once(repo, old))
            res["new"].append(compile_once(repo, new))
        row = {"file": rel}
        for k in ("old", "new"):
            row[k + "_wall"] = min(x["wall"] for x in res[k])
            row[k + "_user"] = min(x["user"] for x in res[k])
            row[k + "_errors"] = res[k][-1]["errors"]
            row[k + "_warnings"] = res[k][-1]["warnings"]
        with open(out, "a") as f:
            f.write(json.dumps(row) + "\n")
        print(f"{rel}: wall {row['old_wall']} -> {row['new_wall']}, user {row['old_user']} -> "
              f"{row['new_user']}, errors {len(row['new_errors'])}", flush=True)


if __name__ == "__main__":
    main()
