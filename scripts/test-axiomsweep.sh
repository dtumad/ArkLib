#!/usr/bin/env bash
# Exercise the dependency executable in this package's Lean search path.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
fixture=PolyFunAxiomSweepTestFixtures.Tainted.DirectSorry
lake build "$fixture" ArkLib.ProofSystem.ConstraintSystem.Basic
lake exe polyfun-axiomsweep --root ArkLib.ProofSystem.ConstraintSystem.Basic --check
status=0
log="$(mktemp)"
trap 'rm -f -- "$log"' EXIT
lake exe polyfun-axiomsweep --root "$fixture" --check >"$log" 2>&1 || status=$?
cat "$log"
[[ "$status" == 1 ]]
grep -Fq "PolyFunAxiomSweepTestFixtures.Tainted.directSorry" "$log"
