#!/usr/bin/env bash
# Run from the root of the project. Only the independent replay needs a large export.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean Audit.lean
python3 scripts/check_examples.py
if [[ ${1:-} == --replay ]]; then
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/proofs.jsonl"; rmdir "$tmp"' EXIT
  lake env leanexport ESC -- ESC.no_eleven_iff_factors ESC.exceptional_misses_five \
    ESC.conjecture_iff_windows ESC.sol_iff_windows ESC.least_fails_2689 ESC.conjecture_iff_missing ESC.conjecture_iff_remaining ESC.conjecture_iff_coverage \
    ESC.problem242_iff_coverage ESC.disproof_iff_residual_failure \
    ESC.conjecture_iff_sieveCoverage ESC.conjecture_iff_dualCoverage > "$tmp/proofs.jsonl"
  lake env leanchecker --from-export "$tmp/proofs.jsonl"
  lake env nanoda_bin scripts/nanoda.json < "$tmp/proofs.jsonl"
fi
