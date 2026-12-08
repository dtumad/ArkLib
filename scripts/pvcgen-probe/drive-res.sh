#!/usr/bin/env bash
# Usage: drive-probe.sh <filelist> <results.jsonl>
set -u
P="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$P/../.." && pwd)"
list="$1"; res="$2"
touch "$res"
while IFS= read -r f; do
  [ -z "$f" ] && continue
  if grep -qF "{\"file\": \"$f\", \"summary\"" "$res"; then continue; fi
  echo "[$(date +%T)] $f" >&2
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" python3 "$P/residual.py" "$REPO" "$f" "$P/census.json" "$P/runs" >> "$res" \
    || echo "{\"file\": \"$f\", \"summary\": true, \"rc\": \"probe-failed\"}" >> "$res"
done < "$list"
