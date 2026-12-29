#!/usr/bin/env bash
# Run what CI runs. Usage: scripts/check.sh [docs|exact|lean]   (default: all three)
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/env.sh
what="${1:-all}"
case "$what" in docs|exact|lean|all) ;; *) echo "unknown check: $what" >&2; exit 2 ;; esac

if [ "$what" = docs ] || [ "$what" = all ]; then
  python3 scripts/check_repo.py
fi
if [ "$what" = exact ] || [ "$what" = all ]; then
  for f in results/*/check.py; do
    echo "== $f"
    python3 -I "$f"
  done
fi
if [ "$what" = lean ] || [ "$what" = all ]; then
  if grep -rnwE 'sorry|admit|axiom|native_decide' lean/Conjectures lean/Conjectures.lean; then
    echo "placeholder or added axiom found" >&2; exit 1
  fi
  audit="$(mktemp)"
  trap 'rm -f "$audit"' EXIT
  (cd lean && lake build && lake env lean ProofAudit.lean) | tee "$audit"
  python3 scripts/check_repo.py --axioms "$audit"
fi
