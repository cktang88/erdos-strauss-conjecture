import ESC
import Lean
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic

/-! A standalone audit. This file adds no declarations to the library. -/
open Lean

-- Check the exact targets independently of the implementation.
example : ESC.Conjecture ↔
    ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := Iff.rfl

example : ESC.Problem242 ↔
    ∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := Iff.rfl

-- Specialize openai/math's ComplexLogarithms target to the local hypothesis.
-- This checks the implication without importing the external proof.
example (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Option Nat.Primes =>
    Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))) :
    ESC.LogScore.PrimeLogs := by
  have hs := h.comp (some : Nat.Primes → Option Nat.Primes) (Option.some_injective _)
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  exact hs.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

#print axioms ESC.Exchange.exchange
#print axioms ESC.Exchange.Route.auxiliary
#print axioms ESC.Exchange.Route.solve
#print axioms ESC.Exchange.via_of_tight
#print axioms ESC.Exchange.exact
#print axioms ESC.Origins.Seed.canonical
#print axioms ESC.Origins.Seed.solve
#print axioms ESC.Origins.Seed.lift_iff
#print axioms ESC.Origins.Seed.target_gcd
#print axioms ESC.Origins.Seed.sign
#print axioms ESC.Origins.Seed.nonsquare
#print axioms ESC.Origins.Seed.target_sign
#print axioms ESC.Origins.normalize
#print axioms ESC.Origins.Seed.transfer
#print axioms ESC.Origins.incoming_iff
#print axioms ESC.Origins.Incoming.smaller
#print axioms ESC.Origins.source_of_tight
#print axioms ESC.Origins.exact
#print axioms ESC.Origins.conjecture_iff
#print axioms ESC.SplitPrime.countertest
#print axioms ESC.SplitPrime.bound
#print axioms ESC.SplitPrime.first
#print axioms ESC.SplitPrime.supply
#print axioms ESC.SplitPrime.ClassHit.quick
#print axioms ESC.SplitPrime.ClassHit.square
#print axioms ESC.SplitPrime.bounded_iff
#print axioms ESC.SplitPrime.complete
#print axioms ESC.TwoModuli.split
#print axioms ESC.FiniteEscape.Positive.mul
#print axioms ESC.FiniteEscape.Positive.pow
#print axioms ESC.FiniteEscape.prime_square
#print axioms ESC.FiniteEscape.seed
#print axioms ESC.FiniteEscape.Positive.no_opposite
#print axioms ESC.FiniteEscape.Positive.no_completion
#print axioms ESC.FiniteEscape.exclude
#print axioms ESC.FiniteEscape.no_norm
#print axioms ESC.GlobalCover.gap
#print axioms ESC.GlobalCover.same_bin
#print axioms ESC.GlobalCover.count
#print axioms ESC.GlobalCover.obstruction
#print axioms ESC.GlobalCover.available_of_rows
#print axioms ESC.PointwiseMoment.noSquare
#print axioms ESC.PointwiseMoment.lower
#print axioms ESC.SurfaceDescent.step
#print axioms ESC.SurfaceDescent.unbounded
#print axioms ESC.SurfaceDescent.exceptional
#print axioms ESC.SurfaceDescent.Lift.dual
#print axioms ESC.SurfaceDescent.Lift.prime
#print axioms ESC.TwoModuli.gcd_dvd
#print axioms ESC.TwoModuli.lift_pair
#print axioms ESC.TwoModuli.encode
#print axioms ESC.TwoModuli.count
#print axioms ESC.VariableForm.transfer
#print axioms ESC.VariableForm.block
#print axioms ESC.VariableForm.linked
#print axioms ESC.VariableForm.Linked.admissible
#print axioms ESC.VariableForm.block_dual
#print axioms ESC.RootLimit.alternative
#print axioms ESC.RootLimit.bound
#print axioms ESC.RootLimit.finite
#print axioms ESC.AllParity.localize
#print axioms ESC.AllParity.mem
#print axioms ESC.AllParity.paired
#print axioms ESC.AllParity.exact
#print axioms ESC.AllParity.iff_match
#print axioms ESC.AllParity.conjecture_iff
#print axioms ESC.NormSwitch.split
#print axioms ESC.NormSwitch.translate
#print axioms ESC.NormSwitch.fifteen
#print axioms ESC.NormSwitch.short
#print axioms ESC.InverseSum.primitive
#print axioms ESC.InverseSum.balanced
#print axioms ESC.ElevenRescue.fixed_same
#print axioms ESC.ElevenRescue.marks
#print axioms ESC.ElevenRescue.lift_mark
#print axioms ESC.ElevenRescue.two_roots
#print axioms ESC.ElevenRescue.neutral89
#print axioms ESC.ElevenRescue.label37
#print axioms ESC.ElevenRescue.label47
#print axioms ESC.ElevenRescue.label683
#print axioms ESC.ElevenRescue.label23
#print axioms ESC.ExceptionLists.place_eq
#print axioms ESC.ExceptionLists.normalize_eq
#print axioms ESC.ExceptionLists.missing_of_exceptional
#print axioms ESC.ExceptionLists.exact
#print axioms ESC.NormEleven.split
#print axioms ESC.NormEleven.residues
#print axioms ESC.NormEleven.target
#print axioms ESC.NormEleven.strip
#print axioms ESC.NormEleven.product
#print axioms ESC.NormEleven.data
#print axioms ESC.ElevenBranch.miss_iff
#print axioms ESC.ElevenBranch.fixed
#print axioms ESC.ElevenBranch.narrow
#print axioms ESC.ElevenBranch.match_of_not_miss
#print axioms ESC.ElevenBranch.conjecture_iff
#print axioms ESC.NormParity.mem
#print axioms ESC.NormParity.odd_card
#print axioms ESC.NormParity.excluded
#print axioms ESC.NormParity.zero_iff
#print axioms ESC.NormParity.paired
#print axioms ESC.NormParity.parity
#print axioms ESC.NormParity.exact
#print axioms ESC.NormParity.of_odd
#print axioms ESC.NormParity.card_eq
#print axioms ESC.NormParity.one
#print axioms ESC.NormChain.Target.sol
#print axioms ESC.NormChain.gap
#print axioms ESC.NormChain.step
#print axioms ESC.NormChain.Target.ratio
#print axioms ESC.NormChain.Target.index
#print axioms ESC.NormChain.Target.remainder
#print axioms ESC.NormChain.first_of_exclusion
#print axioms ESC.NormChain.first_of_pair
#print axioms ESC.NormChain.first_of_three
#print axioms ESC.NormChain.first_of_identity_prime
#print axioms ESC.NormChain.example_pair
#print axioms ESC.Toggle.prod_growth
#print axioms ESC.Toggle.sum_growth
#print axioms ESC.Toggle.extract_prod
#print axioms ESC.Toggle.extract_sum
#print axioms ESC.Toggle.cover_prod
#print axioms ESC.Toggle.cover_sum
#print axioms ESC.Toggle.select_prod
#print axioms ESC.Toggle.select_sum
#print axioms ESC.Toggle.zmod
#print axioms ESC.NormGrowth.assemble
#print axioms ESC.NormGrowth.cover
#print axioms ESC.NormGrowth.opposite
#print axioms ESC.NormDivisor.complement
#print axioms ESC.NormDivisor.decode
#print axioms ESC.NormDivisor.opposite
#print axioms ESC.NormDivisor.of_hit
#print axioms ESC.NormDivisor.exact
#print axioms ESC.NormDivisor.conjecture_iff
#print axioms ESC.Frontier.Cut.small
#print axioms ESC.Frontier.box
#print axioms ESC.Frontier.need_iff
#print axioms ESC.Frontier.conjecture_iff
#print axioms ESC.GIndex.index
#print axioms ESC.GIndex.pair_iff
#print axioms ESC.GIndex.marked
#print axioms ESC.GIndex.lower
#print axioms ESC.GIndex.positive
#print axioms ESC.Seven.multiplier
#print axioms ESC.Seven.small8
#print axioms ESC.Seven.sharp
#print axioms ESC.Periods.even_last
#print axioms ESC.Unitary.ordered_root
#print axioms ESC.GWindow.Row.factor
#print axioms ESC.GWindow.Row.solve
#print axioms ESC.GWindow.of_entry
#print axioms ESC.GWindow.Row.root
#print axioms ESC.GWindow.Row.five
#print axioms ESC.GWindow.gap
#print axioms ESC.GWindow.direct
#print axioms ESC.GWindow.window
#print axioms ESC.Tensor.four
#print axioms ESC.ArithmeticTensor.identity
#print axioms ESC.ArithmeticTensor.excess
#print axioms ESC.ArithmeticTensor.rows
#print axioms ESC.ArithmeticTensor.divisors
#print axioms ESC.ArithmeticTensor.marked
#print axioms ESC.ArithmeticTensor.same_outputs
#print axioms ESC.ArithmeticTensor.counts
#print axioms ESC.ArithmeticTensor.scores
#print axioms ESC.Periods.gap
#print axioms ESC.Periods.multiplier
#print axioms ESC.Periods.small
#print axioms ESC.Periods.cofactor
#print axioms ESC.Periods.small7
#print axioms ESC.Dedekind.Box.short
#print axioms ESC.Dedekind.Box.factors
#print axioms ESC.Dedekind.Box.candidate
#print axioms ESC.Dedekind.Box.win
#print axioms ESC.Dedekind.Box.encode
#print axioms ESC.Dedekind.example_hit
#print axioms ESC.LargeG.not_direct
#print axioms ESC.LargeG.inverse_iff
#print axioms ESC.LargeG.orientation
#print axioms ESC.LargeG.witness_iff
#print axioms ESC.LargeG.boundary
#print axioms ESC.LargeG.example_1201
#print axioms ESC.Heights.escape
#print axioms ESC.Heights.affine
#print axioms ESC.DualFactor.ratio
#print axioms ESC.DualFactor.size
#print axioms ESC.DualFactor.cutoff
#print axioms ESC.DualFactor.core_cutoff
#print axioms ESC.DualFactor.equality
#print axioms ESC.LogScore.distinct
#print axioms ESC.LogScore.recover
#print axioms ESC.LogScore.nonempty
#print axioms ESC.LogScore.found
#print axioms ESC.LogScore.exact
#print axioms ESC.ThreeLift.digit
#print axioms ESC.ThreeLift.Chain.multiple
#print axioms ESC.ThreeLift.Chain.lift
#print axioms ESC.ThreeLift.Chain.solve
#print axioms ESC.ThreeLift.rigid
#print axioms ESC.ThreeLift.example_840841
#print axioms ESC.Tensor.rows
#print axioms ESC.Tensor.left_divisors
#print axioms ESC.Tensor.right_divisors
#print axioms ESC.Tensor.involutive
#print axioms ESC.Tensor.moves_target
#print axioms ESC.Tensor.same_tensor
#print axioms ESC.Tensor.counts
#print axioms ESC.Tensor.scores
#print axioms ESC.Fiber.score_iff
#print axioms ESC.Fiber.overlap
#print axioms ESC.Fiber.capacity
#print axioms ESC.Fiber.solve
#print axioms ESC.Fiber.example_1201
#print axioms ESC.Encounter.of_divisor
#print axioms ESC.Encounter.Found.opposite
#print axioms ESC.Encounter.sizes
#print axioms ESC.Encounter.of_hit
#print axioms ESC.Encounter.exact
#print axioms ESC.Encounter.need
#print axioms ESC.Encounter.conjecture_iff
#print axioms ESC.PrimeBound.multiplier
#print axioms ESC.PrimeBound.small
#print axioms ESC.PrimeBound.cofactor
#print axioms ESC.PrimeBound.need_iff
#print axioms ESC.PrimeBound.conjecture_iff
#print axioms ESC.Avoid.escape
#print axioms ESC.Avoid.fresh
#print axioms ESC.Avoid.large
#print axioms ESC.Avoid.cost_127
#print axioms ESC.Avoid.mordell
#print axioms ESC.Avoid.initial
#print axioms ESC.SmallRoot.opposite
#print axioms ESC.SmallRoot.avoid
#print axioms ESC.SmallRoot.table
#print axioms ESC.SmallRoot.bound
#print axioms ESC.SmallRoot.pattern
#print axioms ESC.SmallRoot.Pattern.opposite
#print axioms ESC.SmallRoot.Pattern.solve
#print axioms ESC.SmallRoot.iff_pattern
#print axioms ESC.Mixing.character_sum
#print axioms ESC.Mixing.score_iff
#print axioms ESC.Mixing.target
#print axioms ESC.Mixing.solve
#print axioms ESC.Mixing.of_divisor
#print axioms ESC.Mixing.defect
#print axioms ESC.Mixing.of_defect
#print axioms ESC.Mixing.example_534601
#print axioms ESC.OpenAITransfer.paired_rows
#print axioms ESC.OpenAITransfer.fresh
#print axioms ESC.OpenAITransfer.short_escape
#print axioms ESC.Unitary.root_iff
#print axioms ESC.Unitary.normalize
#print axioms ESC.Unitary.ordered
#print axioms ESC.Unitary.iff_opposite
#print axioms ESC.Unitary.iff_divisors
#print axioms ESC.Unitary.conjecture_iff_remaining
#print axioms ESC.Negative.exact
#print axioms ESC.Negative.of_quick
#print axioms ESC.Negative.of_tight
#print axioms ESC.DistinctRows.shared
#print axioms ESC.DistinctRows.separate
#print axioms ESC.DistinctRows.two_positions
#print axioms ESC.DistinctRows.gap
#print axioms ESC.DistinctRows.nonadjacent
#print axioms ESC.SecondPrime.supply
#print axioms ESC.SecondPrime.separated
#print axioms ESC.SecondPrime.injective
#print axioms ESC.SecondPrime.same_row
#print axioms ESC.SmallK.reciprocal_sign
#print axioms ESC.SmallK.exceptional
#print axioms ESC.SmallK.joint
#print axioms ESC.SmallK.joint_five
#print axioms ESC.SmallK.repair_eleven
#print axioms ESC.Leaves.exact
#print axioms ESC.Leaves.Root.bound
#print axioms ESC.Leaves.linked
#print axioms ESC.Leaves.route
#print axioms ESC.Leaves.conjecture_iff_remaining
#print axioms ESC.Crossing.paired
#print axioms ESC.Crossing.rigid
#print axioms ESC.Crossing.progression
#print axioms ESC.Link.join
#print axioms ESC.Link.short_edge
#print axioms ESC.Link.separated
#print axioms ESC.Link.three
#print axioms ESC.Link.example_944329
#print axioms ESC.Link.example_171292489
#print axioms ESC.Union.cross
#print axioms ESC.Union.progression
#print axioms ESC.Change.small
#print axioms ESC.Change.seven_iff
#print axioms ESC.Change.seven_hit
#print axioms ESC.Change.example_seven
#print axioms ESC.Continuant.regular_iff
#print axioms ESC.Continuant.rotate_iff
#print axioms ESC.Continuant.no_rotation
#print axioms ESC.Continuant.example_583801
#print axioms ESC.PointwiseScan.scalar_order
#print axioms ESC.PointwiseScan.transfer_power
#print axioms ESC.lopez_iff_comparable
#print axioms ESC.Lopez.quickII
#print axioms ESC.lopez_factorial_interval
#print axioms ESC.lopez_cutoff_2521
#print axioms ESC.fixedD_product
#print axioms ESC.fixedD_windows_iff
#print axioms ESC.fourthResidual_iff_no_small_offset
#print axioms ESC.fourthResidual_of_not_quickII
#print axioms ESC.Linear.exchange_iff
#print axioms ESC.Linear.reduced_iff
#print axioms ESC.period_bound_of_no_offset
#print axioms ESC.UnitSquare.small_symbol
#print axioms ESC.Transport.escape
#print axioms ESC.Transport.pair_gap
#print axioms ESC.Multipliers.forced_divisor
#print axioms ESC.Multipliers.prime_cube_obstruction
#print axioms ESC.Lift.unbounded_gap
#print axioms ESC.Lift.isolated_1201
#print axioms ESC.Blocks.paired_block_bound
#print axioms ESC.Blocks.rich_blocks
#print axioms ESC.Amplify.card_scaled
#print axioms ESC.Amplify.no_single_merge
#print axioms ESC.Adaptive.no_dual
#print axioms ESC.Adaptive.no_offset
#print axioms ESC.FirstPair.first_orientation
#print axioms ESC.FirstPair.first_iff
#print axioms ESC.FirstPair.second_orientation
#print axioms ESC.FirstPair.reverse_fixed
#print axioms ESC.Inverse.conjecture_iff_mordell
#print axioms ESC.Inverse.mordell_iff
#print axioms ESC.Inverse.descend_upper
#print axioms ESC.Inverse.ascend_direct
#print axioms ESC.One.iff_family
#print axioms ESC.One.iff_rows
#print axioms ESC.One.UnitHit.sol
#print axioms ESC.Inverse.hit_iff_complement
#print axioms ESC.Inverse.complement_unique
#print axioms ESC.GlobalII.rescue_negative
#print axioms ESC.Inverse.exists_data
#print axioms ESC.Inverse.Data.unique
#print axioms ESC.Inverse.exact_test
#print axioms ESC.Inverse.solve
#print axioms ESC.Inverse.four_hits
#print axioms ESC.Inverse.lift_example
#print axioms ESC.GlobalII.simultaneous
#print axioms ESC.GlobalII.rescue
#print axioms ESC.Coupled.frequent_19
#print axioms ESC.Coupled.binomial_hit
#print axioms ESC.Composite.shared_iff
#print axioms ESC.Composite.three_iff
#print axioms ESC.Composite.shared_16267729
#print axioms ESC.Repair.double_iff_dual
#print axioms ESC.Repair.double_two_rows
#print axioms ESC.Repair.solve_sum
#print axioms ESC.Neighbors.full_iff
#print axioms ESC.Neighbors.recover
#print axioms ESC.Neighbors.unique_index
#print axioms ESC.Neighbors.examples
#print axioms ESC.Remainder.factor
#print axioms ESC.Remainder.upper_factor
#print axioms ESC.Remainder.upper_solve
#print axioms ESC.Remainder.solve
#print axioms ESC.Remainder.example_16267729
#print axioms ESC.FirstPair.first_product
#print axioms ESC.FirstPair.progression_quick
#print axioms ESC.FirstPair.swap_offset
#print axioms ESC.FirstPair.miss_131041
#print axioms ESC.FirstPair.hit_241921
#print axioms ESC.Split.pair_iff
#print axioms ESC.Split.necessary
#print axioms ESC.Split.sufficient
#print axioms ESC.Split.split_9601
#print axioms ESC.sol_iff_g7_pair
#print axioms ESC.Mordell.small_symbol
#print axioms ESC.linear_pair_bound
#print axioms ESC.sol_iff_short_pair
#print axioms ESC.conjecture_iff_pointwise
#print axioms ESC.TwoShift.shortII_iff_threeRows
#print axioms ESC.rotation_growth
#print axioms ESC.rotation_bound
#print axioms ESC.quick_iff_threeRows
#print axioms ESC.isolated_iff
#print axioms ESC.conjecture_iff_focus
#print axioms ESC.sol_iff_isolated
#print axioms ESC.sol_iff_pairHit
#print axioms ESC.disproof_iff_exhaustion
#print axioms ESC.no_eleven_iff_factors
#print axioms ESC.exceptional_misses_five
#print axioms ESC.conjecture_iff_windows
#print axioms ESC.sol_iff_windows
#print axioms ESC.conjecture_iff_coverage
#print axioms ESC.conjecture_iff_remaining
#print axioms ESC.conjecture_iff_missing
#print axioms ESC.tightI_iff_squarefreeHit
#print axioms ESC.least_fails_2689
#print axioms ESC.quick_or_tight
#print axioms ESC.problem242_iff_coverage
#print axioms ESC.disproof_iff_residual_failure
#print axioms ESC.simultaneous_barriers
#print axioms ESC.CrossShift.no_reverse_2521
#print axioms ESC.Claims.missed_primes
#print axioms ESC.Transfer.residual_shortII_iff
#print axioms ESC.Transfer.sol_iff_hybrid

-- Iterate over the declarations of local modules, including private theorems.
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`ESC).isPrefixOf modName do continue
    mods := mods + 1
    for decl in data.constNames do
      let some ci := env.find? decl | throwError "Missing declaration {decl}"
      if let .axiomInfo _ := ci then throwError "Local axiom {decl}"
      if !ci.isTheorem then continue
      count := count + 1
      for ax in ← collectAxioms decl do
        unless ax ∈ allowed do throwError "{decl} depends on {ax}"
  if count == 0 then throwError "No theorems were checked"
  logInfo m!"Audited {count} theorem declarations in {mods} ESC modules."
