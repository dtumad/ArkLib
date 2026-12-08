#!/usr/bin/env python3
"""Probe each top-level step of each candidate proof of one file with `pvcgen`.

Usage: probe.py <repo> <file> <census.json> <outdir> [--all]

Before every top-level tactic line of a candidate's tactic proof, and once after its last line,
inserts `probe_pvcgen N`. The probe runs `(all_goals pvcgen); done` on the goals at that point,
logs whether that closed them, the heartbeat counter and the probe's own cost, and backtracks.
The original proof therefore still runs, and the counters between probes give its cost.

Prints one JSON line per candidate with its probes, and a summary line for the file.
"""
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

PROBE_DEF = r'''
meta section
open Lean Elab Tactic in
elab "probe_pvcgen " id:num : tactic => do
  let gs ← getUnsolvedGoals
  if gs.isEmpty then
    logInfo m!"PROBE {id.getNat} nogoals {← IO.getNumHeartbeats} 0 0 0"
    return
  let s ← saveState
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let ok ← tryCatchRuntimeEx
    (do
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) <|
        withCurrHeartbeats <| evalTactic (← `(tactic| (all_goals pvcgen); done))
      pure true)
    (fun _ => pure false)
  let h1 ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  s.restore
  logInfo m!"PROBE {id.getNat} {if ok then "closed" else "open"} {h0} {h1 - h0} {t1 - t0} {gs.length}"

open Lean Elab Tactic in
elab "probe_residual " id:num : tactic => do
  let gs ← getUnsolvedGoals
  if gs.isEmpty then return
  let s ← saveState
  let before ← gs.mapM fun g => do return toString (← Meta.ppGoal g)
  let after ← tryCatchRuntimeEx
    (do
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) <|
        withCurrHeartbeats <| evalTactic (← `(tactic| all_goals pvcgen))
      (← getUnsolvedGoals).mapM fun g => do return toString (← Meta.ppGoal g))
    (fun e => do return [s!"EXCEPTION {← e.toMessageData.toString}"])
  s.restore
  logInfo m!"RESIDUAL {id.getNat} {Json.compress (toJson (before, after))}"
end
'''
LEAN_OPTS = ["-DautoImplicit=false", "-Dpp.unicode.fun=true", "-DmaxHeartbeats=0"]
SKIP = re.compile(r"^(\||<;>|\)|\]|\}|--|/-|at\b|with\b|using\b|fun\b|=>|⟨|_\s|calc\b|termination_by|decreasing_by|where\b)")
RESIDUAL = os.environ.get("RESIDUAL") == "1"
RES_RE = re.compile(r"^RESIDUAL (\d+) (.*)$", re.S)
PROBE_RE = re.compile(r"^PROBE (\d+) (\w+) (\d+) (\d+) (\d+) (\d+)")


def indent(l):
    return len(l) - len(l.lstrip(" "))


def main():
    repo, rel, census, outdir = Path(sys.argv[1]), sys.argv[2], sys.argv[3], Path(sys.argv[4])
    take_all = "--all" in sys.argv
    cands = [d for d in json.load(open(census))
             if d["file"] == rel and d["tactic"]
             and set(d["tags"]) & {"event", "dist", "wp", "security"}]
    src = (repo / rel).read_text().split("\n")
    by_start = {d["line"] - 1: d for d in cands}
    last_import = max(i for i, l in enumerate(src) if re.match(r"^(public |meta )*import ", l))

    out, origin = [], []   # origin[n]: ("src", i) or ("probe", pid) or ("extra", None)
    probes = {}            # pid -> (cand start, original line index, remaining proof lines)
    pid = 0

    def emit(line, o):
        out.append(line)
        origin.append(o)

    i = 0
    while i < len(src):
        if i in by_start:
            d = by_start[i]
            end = d["end"]
            text = "\n".join(src[i:end])
            m = re.search(r":=\s*by\b", text)
            # line index of `by`
            by_line = i + text[: m.end()].count("\n")
            after = src[by_line][len(src[by_line]) - len(text[: m.end()].split("\n")[-1]) + 0:]
            for k in range(i, by_line):
                emit(src[k], ("src", k))
            head = text[: m.end()].split("\n")[-1]
            rest = src[by_line][len(head):]
            body = [k for k in range(by_line + 1, end) if src[k].strip()]
            if rest.strip():
                # proof starts on the `by` line: probe once before it
                pid += 1
                probes[pid] = (i, by_line, 1 + len(body))
                emit(head + f" probe_residual {pid};" + rest, ("src", by_line))
                for k in range(by_line + 1, end):
                    emit(src[k], ("src", k))
                i = end
                continue
            emit(src[by_line], ("src", by_line))
            if not body:
                i = end
                continue
            base = indent(src[body[0]])
            pid += 1
            probes[pid] = (i, body[0], len(body))
            emit(" " * base + f"probe_residual {pid}", ("probe", pid))
            for k in range(by_line + 1, end):
                emit(src[k], ("src", k))
            i = end
            continue
        emit(src[i], ("src", i))
        if i == last_import:
            emit("import VCVio.ProgramLogic.Tactics.Unary.Pvcgen", ("extra", None))
            for l in PROBE_DEF.split("\n"):
                emit(l, ("extra", None))
        i += 1

    tmpdir = outdir / "tmp"
    tmpdir.mkdir(parents=True, exist_ok=True)
    tmp = tmpdir / (rel.replace("/", "__").removesuffix(".lean") + "__residual.lean")
    tmp.write_text("\n".join(out))
    t0 = time.time()
    try:
        r = subprocess.run(["lake", "env", "lean", "--json", *LEAN_OPTS, str(tmp)], cwd=repo,
                           capture_output=True, text=True,
                           timeout=int(os.environ.get("HARNESS_TIMEOUT", "2400")))
        log, rc = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        log, rc = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), -9
    wall = time.time() - t0
    (tmpdir / (tmp.name + ".log")).write_text(log)

    # owner of each output line: candidate start whose span contains it
    owner = {}
    cur = None
    for n, (kind, oi) in enumerate(origin):
        if kind == "src":
            cur = next((s for s, d in by_start.items() if s <= oi < d["end"]), None) \
                if (cur is None or not (cur <= oi < by_start[cur]["end"])) else cur
        elif kind == "probe":
            cur = probes[oi][0]
        else:
            cur = None
        if cur is not None:
            owner[n] = cur

    res = {s: {"errors": [], "probes": []} for s in by_start}
    stray = []
    for raw in log.splitlines():
        if not raw.startswith("{"):
            continue
        try:
            m = json.loads(raw)
        except json.JSONDecodeError:
            continue
        sev, data, ln = m.get("severity"), m.get("data", ""), m["pos"]["line"] - 1
        rm = RES_RE.match(data)
        if rm:
            p = int(rm.group(1))
            s, k, remaining = probes[p]
            before, after = json.loads(rm.group(2))
            res[s]["probes"].append({"id": p, "line": k + 1, "before": before, "after": after})
            continue
        pm = PROBE_RE.match(data)
        if pm:
            p = int(pm.group(1))
            s, k, remaining = probes[p]
            res[s]["probes"].append({
                "id": p, "line": k + 1, "remaining": remaining, "status": pm.group(2),
                "hb": int(pm.group(3)) // 1000, "cost": int(pm.group(4)) // 1000,
                "ms": int(pm.group(5)) // 1000000, "goals": int(pm.group(6))})
            continue
        if sev == "error":
            s = owner.get(ln)
            if s is None:
                stray.append((ln + 1, data[:300]))
            else:
                res[s]["errors"].append(data[:1500])
    for s, d in sorted(by_start.items()):
        ps = sorted(res[s]["probes"], key=lambda p: p["id"])
        print(json.dumps({
            "file": rel, "line": d["line"], "name": d["name"], "nlines": d["nlines"],
            "tags": d["tags"], "errors": res[s]["errors"][:3], "probes": ps}))
    print(json.dumps({"file": rel, "summary": True, "rc": rc, "wall": round(wall, 1),
                      "nprobes": pid, "stray": stray[:20]}))


if __name__ == "__main__":
    main()
