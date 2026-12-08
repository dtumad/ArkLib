# Probing ArkLib with `pvcgen`

These scripts measure where VCVio's `pvcgen` tactic can replace steps of ArkLib's proofs, and at
what cost in heartbeats. They expect to sit two folders below the repository root, as here, and
call `lake env lean` on modified copies of ArkLib's files, so ArkLib must be built first. Results
are written as JSON lines; they are not kept in this folder.

## Pipeline

1. `census.py` lists the declarations whose statements are about oracle computations
   (`census.json`), with tags such as `event`, `run`, `simulateQ` and `support`.
2. `probe.py` (driven by `drive-probe.sh`) inserts a probe before every top-level tactic of each
   candidate proof. The probe runs `(all_goals pvcgen); done`, records whether it closed the goals
   and what it cost, and backtracks, so the original proof still runs and gives the baseline cost.
   `variant.py`, `control.py` and `residual.py` are the same probe with other tactics, a control
   run, and the goal `pvcgen` leaves (`drive-variant.sh`, `drive-control.sh`, `drive-res.sh`).
3. `analyze.py` summarizes the probe results: the best cut per candidate and the cost of `pvcgen`
   against the steps it replaces.
4. `choose.py`, `apply.py`, `agent_edits.py` and `fixloop.py` pick replacements, apply them to the
   sources, and repair the edited copies until they compile without warnings.
5. `hb.py` and `hb_report.py` count the heartbeats of each declaration a diff rewrites, before and
   after, and join them with the lines saved. `select.py` keeps the rewrites that pass a cost rule.
   `timing.py`, `finishers.py` and `routes.py` compare whole-file cost, other finishers, and the
   route `pvcgen?` reports.
6. `harness.py` (driven by `drive.sh`) tries one tactic in place of each whole candidate proof.

## Results kept here

- `hb-demo-report.txt`: per declaration, lines saved and heartbeats before and after, for the 65
  rewrites measured for Verified-zkEVM/ArkLib#1710.
- `keep.json`: the 40 of them that rule kept.

On 2026-12-04, against ArkLib's `main` and VCVio before Verified-zkEVM/VCVio#1455, the probe covered
2,115 sites in 1,157 declarations. `pvcgen` replaced at least two lines at 156 sites, 369 lines in
all, at 1,154k heartbeats against 36k for the steps it replaced.
