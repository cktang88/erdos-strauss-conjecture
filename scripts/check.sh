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
  lake env leanexport ESC -- ESC.Inverse.hit_iff_complement ESC.Inverse.complement_unique ESC.GlobalII.rescue_negative \
    ESC.Crossing.paired ESC.Crossing.rigid ESC.Crossing.progression \
    ESC.Link.join ESC.Link.short_edge ESC.Link.separated \
    ESC.Link.three ESC.Link.example_944329 ESC.Link.example_171292489 \
    ESC.Union.cross ESC.Union.progression ESC.Change.small \
    ESC.Change.seven_iff ESC.Change.seven_hit ESC.Change.example_seven \
    ESC.Continuant.regular_iff ESC.Continuant.rotate_iff ESC.Continuant.no_rotation \
    ESC.Continuant.example_583801 ESC.PointwiseScan.scalar_order ESC.PointwiseScan.transfer_power \
    ESC.Negative.exact ESC.Negative.of_quick ESC.Negative.of_tight \
    ESC.DistinctRows.shared ESC.DistinctRows.separate ESC.DistinctRows.two_positions \
    ESC.DistinctRows.gap ESC.DistinctRows.nonadjacent ESC.SecondPrime.supply \
    ESC.SecondPrime.separated ESC.SecondPrime.injective ESC.SecondPrime.same_row \
    ESC.SmallK.reciprocal_sign ESC.SmallK.exceptional ESC.SmallK.joint \
    ESC.SmallK.joint_five ESC.SmallK.repair_eleven ESC.Leaves.exact \
    ESC.Leaves.Root.bound ESC.Leaves.linked ESC.Leaves.route \
    ESC.Leaves.conjecture_iff_remaining \
    ESC.Inverse.conjecture_iff_mordell ESC.Inverse.mordell_iff ESC.Inverse.descend_upper \
    ESC.Inverse.ascend_direct ESC.One.iff_family ESC.One.iff_rows \
    ESC.One.UnitHit.sol \
    ESC.Inverse.exists_data ESC.Inverse.Data.unique ESC.Inverse.exact_test ESC.Inverse.solve ESC.Inverse.four_hits ESC.Inverse.lift_example \
    ESC.GlobalII.simultaneous ESC.GlobalII.rescue \
    ESC.Coupled.frequent_19 ESC.Coupled.binomial_hit \
    ESC.Composite.shared_iff ESC.Composite.three_iff ESC.Composite.shared_16267729 \
    ESC.Repair.double_iff_dual ESC.Repair.double_two_rows ESC.Repair.solve_sum \
    ESC.Neighbors.full_iff ESC.Neighbors.recover ESC.Neighbors.unique_index ESC.Neighbors.examples \
    ESC.Remainder.example_16267729 ESC.Remainder.solve ESC.Remainder.upper_solve \
    ESC.FirstPair.first_iff ESC.FirstPair.reverse_fixed \
    ESC.FirstPair.first_product ESC.FirstPair.progression_quick \
    ESC.FirstPair.swap_offset ESC.FirstPair.miss_131041 ESC.FirstPair.hit_241921 \
    ESC.Split.pair_iff ESC.Split.necessary ESC.Split.sufficient ESC.Split.split_9601 \
    ESC.Transport.escape ESC.Transport.pair_gap \
    ESC.Multipliers.forced_divisor ESC.Multipliers.prime_cube_obstruction \
    ESC.Lift.unbounded_gap ESC.Lift.isolated_1201 \
    ESC.Blocks.paired_block_bound ESC.Blocks.rich_blocks \
    ESC.Amplify.card_scaled ESC.Amplify.no_single_merge \
    ESC.Adaptive.no_dual ESC.Adaptive.no_offset \
    ESC.sol_iff_g7_pair ESC.conjecture_iff_pointwise ESC.disproof_iff_exhaustion ESC.conjecture_iff_focus ESC.sol_iff_pairHit \
    ESC.quick_iff_threeRows ESC.rotation_bound ESC.period_bound_of_no_offset \
    ESC.fixedD_windows_iff ESC.lopez_factorial_interval ESC.Lopez.quickII ESC.lopez_cutoff_2521 \
    ESC.no_eleven_iff_factors ESC.exceptional_misses_five \
    ESC.conjecture_iff_windows ESC.sol_iff_windows ESC.least_fails_2689 ESC.conjecture_iff_missing ESC.conjecture_iff_remaining ESC.conjecture_iff_coverage \
    ESC.problem242_iff_coverage ESC.disproof_iff_residual_failure \
    ESC.conjecture_iff_sieveCoverage ESC.conjecture_iff_dualCoverage > "$tmp/proofs.jsonl"
  lake env leanchecker --from-export "$tmp/proofs.jsonl"
  lake env nanoda_bin scripts/nanoda.json < "$tmp/proofs.jsonl"
fi
