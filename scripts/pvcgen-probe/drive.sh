#!/usr/bin/env bash
# Run harness.py for one variant over a list of files, skipping files already done.
# Usage: drive.sh <variant> <filelist> <results.jsonl> [--all]
set -u
P="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$P/../.." && pwd)"
variant="$1"; list="$2"; res="$3"; shift 3
touch "$res"
while IFS= read -r f; do
  [ -z "$f" ] && continue
  if grep -q "\"file\": \"$f\", \"variant\": \"$variant\", \"summary\"" "$res"; then continue; fi
  echo "[$(date +%T)] $variant $f" >&2
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" python3 "$P/harness.py" "$REPO" "$f" "$P/census.json" \
    "$variant" "$P/runs" "$@" >> "$res" || echo "{\"file\": \"$f\", \"variant\": \"$variant\", \"summary\": true, \"rc\": \"harness-failed\"}" >> "$res"
done < "$list"
