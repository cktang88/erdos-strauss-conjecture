#!/usr/bin/env bash
# Run from the root of the project. Only the independent replay needs a large export.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean Audit.lean
python3 scripts/check_examples.py
python3 scripts/projective_span.py
python3 scripts/projective_prune.py
python3 scripts/norm_rotation.py
python3 -B scripts/norm_reroute.py
python3 -B scripts/reserve_cover.py
python3 -B scripts/ternary.py
python3 -B scripts/negative_offset.py
python3 -B scripts/quotient_checks.py
python3 -B scripts/vieta_orbits.py
python3 -B scripts/thirds.py
python3 -B scripts/frame_group.py
python3 -B scripts/primitive_orbit.py
python3 -B scripts/auxiliary_frame.py
python3 -B scripts/mixed_frame.py
python3 -B scripts/crt_shear.py
python3 -B scripts/form_exchange.py
python3 -B scripts/lattice_basis.py
python3 -B scripts/directed_signs.py
python3 -B scripts/scaled_frame.py
python3 -B scripts/hard_primes.py baseline --bound 2000000
python3 -B scripts/hard_primes.py signature 8803369 1001547692209 100001296903369
python3 -B scripts/pseudo_primes.py --bound 1000000
python3 -B scripts/pseudo_primes.py --near 1009 1129 1201 1801 1969 2041 --kmax 3000
python3 -B scripts/xy_forms.py
python3 -B scripts/phase.py
python3 -B scripts/phase_sparse.py
python3 -B scripts/collective.py
python3 -BI scripts/norm_target.py
python3 -BI scripts/norm_packets.py
python3 -BI scripts/norm_spectrum.py
python3 -BI scripts/norm_filter.py
python3 -B scripts/numerator_controls.py
if [[ ${1:-} == --replay ]]; then
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/proofs.jsonl"; rmdir "$tmp"' EXIT
  lake env leanexport ESC -- ESC.NormSigns.massFloor ESC.NormSigns.gramDet ESC.NormSigns.gramSign ESC.NormSigns.oddPacket \
    ESC.NormSigns.signedHead ESC.NormSigns.translate ESC.NormSigns.normEquation ESC.NormSigns.triple \
    ESC.OddCycle.parity ESC.OddCycle.atOffset ESC.Inverse.hit_iff_complement ESC.Inverse.complement_unique ESC.GlobalII.rescue_negative \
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
    ESC.OpenAITransfer.paired_rows ESC.OpenAITransfer.fresh ESC.OpenAITransfer.short_escape \
    ESC.Unitary.root_iff ESC.Unitary.normalize ESC.Unitary.ordered \
    ESC.Unitary.iff_opposite ESC.Unitary.iff_divisors ESC.Unitary.conjecture_iff_remaining \
    ESC.Avoid.escape ESC.Avoid.fresh ESC.Avoid.large \
    ESC.Avoid.cost_127 ESC.Avoid.mordell ESC.Avoid.initial \
    ESC.SmallRoot.opposite ESC.SmallRoot.avoid ESC.SmallRoot.table \
    ESC.SmallRoot.bound ESC.SmallRoot.pattern ESC.SmallRoot.Pattern.opposite \
    ESC.SmallRoot.Pattern.solve ESC.SmallRoot.iff_pattern ESC.Mixing.character_sum \
    ESC.Mixing.score_iff ESC.Mixing.target ESC.Mixing.solve \
    ESC.Mixing.of_divisor ESC.Mixing.defect ESC.Mixing.of_defect \
    ESC.Mixing.example_534601 \
    ESC.Encounter.of_divisor ESC.Encounter.Found.opposite ESC.Encounter.sizes \
    ESC.Encounter.of_hit ESC.Encounter.exact ESC.Encounter.need \
    ESC.Encounter.conjecture_iff ESC.PrimeBound.multiplier ESC.PrimeBound.small \
    ESC.PrimeBound.cofactor ESC.PrimeBound.need_iff ESC.PrimeBound.conjecture_iff \
    ESC.Tensor.rows ESC.Tensor.left_divisors ESC.Tensor.right_divisors \
    ESC.Tensor.involutive ESC.Tensor.moves_target ESC.Tensor.same_tensor \
    ESC.Tensor.counts ESC.Tensor.scores ESC.Fiber.score_iff \
    ESC.Fiber.overlap ESC.Fiber.capacity ESC.Fiber.solve \
    ESC.Fiber.example_1201 \
    ESC.LogScore.distinct ESC.LogScore.recover ESC.LogScore.nonempty \
    ESC.LogScore.found ESC.LogScore.exact ESC.ThreeLift.digit \
    ESC.ThreeLift.Chain.multiple ESC.ThreeLift.Chain.lift ESC.ThreeLift.Chain.solve \
    ESC.ThreeLift.rigid ESC.ThreeLift.example_840841 \
    ESC.DualFactor.ratio ESC.DualFactor.size ESC.DualFactor.cutoff \
    ESC.DualFactor.core_cutoff ESC.DualFactor.equality \
    ESC.LargeG.not_direct ESC.LargeG.inverse_iff ESC.LargeG.orientation \
    ESC.LargeG.witness_iff ESC.LargeG.boundary ESC.LargeG.example_1201 \
    ESC.Heights.escape ESC.Heights.affine \
    ESC.Unitary.ordered_root ESC.GWindow.Row.factor ESC.GWindow.Row.solve \
    ESC.GWindow.of_entry ESC.GWindow.Row.root ESC.GWindow.Row.five \
    ESC.GWindow.gap ESC.GWindow.direct ESC.GWindow.window \
    ESC.Tensor.four ESC.ArithmeticTensor.identity ESC.ArithmeticTensor.excess \
    ESC.ArithmeticTensor.rows ESC.ArithmeticTensor.divisors ESC.ArithmeticTensor.marked \
    ESC.ArithmeticTensor.same_outputs ESC.ArithmeticTensor.counts ESC.ArithmeticTensor.scores \
    ESC.Periods.gap ESC.Periods.multiplier ESC.Periods.small \
    ESC.Periods.cofactor ESC.Periods.small7 ESC.Dedekind.Box.short \
    ESC.Dedekind.Box.factors ESC.Dedekind.Box.candidate ESC.Dedekind.Box.win \
    ESC.Dedekind.Box.encode ESC.Dedekind.example_hit \
    ESC.Periods.even_last \
    ESC.GIndex.index ESC.GIndex.pair_iff ESC.GIndex.marked \
    ESC.GIndex.lower ESC.GIndex.positive ESC.Seven.multiplier \
    ESC.Seven.small8 ESC.Seven.sharp \
    ESC.NormDivisor.complement ESC.NormDivisor.decode ESC.NormDivisor.opposite \
    ESC.NormDivisor.of_hit ESC.NormDivisor.exact ESC.NormDivisor.conjecture_iff \
    ESC.Frontier.Cut.small ESC.Frontier.box ESC.Frontier.need_iff \
    ESC.Frontier.conjecture_iff \
    ESC.Toggle.prod_growth ESC.Toggle.sum_growth ESC.Toggle.extract_prod \
    ESC.Toggle.extract_sum ESC.Toggle.cover_prod ESC.Toggle.cover_sum \
    ESC.Toggle.select_prod ESC.Toggle.select_sum ESC.Toggle.zmod \
    ESC.NormGrowth.assemble ESC.NormGrowth.cover ESC.NormGrowth.opposite \
    ESC.ExceptionLists.place_eq ESC.ExceptionLists.normalize_eq ESC.ExceptionLists.missing_of_exceptional \
    ESC.ExceptionLists.exact ESC.NormEleven.split ESC.NormEleven.residues \
    ESC.NormEleven.target ESC.NormEleven.strip ESC.NormEleven.product \
    ESC.NormEleven.data ESC.ElevenBranch.miss_iff ESC.ElevenBranch.fixed \
    ESC.ElevenBranch.narrow ESC.ElevenBranch.match_of_not_miss ESC.ElevenBranch.conjecture_iff \
    ESC.NormParity.mem ESC.NormParity.odd_card ESC.NormParity.excluded \
    ESC.NormParity.zero_iff ESC.NormParity.paired ESC.NormParity.parity \
    ESC.NormParity.exact ESC.NormParity.of_odd ESC.NormParity.card_eq \
    ESC.NormParity.one ESC.NormChain.Target.sol ESC.NormChain.gap \
    ESC.NormChain.step ESC.NormChain.Target.ratio ESC.NormChain.Target.index \
    ESC.NormChain.Target.remainder ESC.NormChain.first_of_exclusion ESC.NormChain.first_of_pair \
    ESC.NormChain.first_of_three ESC.NormChain.first_of_identity_prime ESC.NormChain.example_pair \
    ESC.AllParity.localize ESC.AllParity.mem ESC.AllParity.paired \
    ESC.AllParity.exact ESC.AllParity.iff_match ESC.AllParity.conjecture_iff \
    ESC.NormSwitch.split ESC.NormSwitch.translate ESC.NormSwitch.fifteen \
    ESC.NormSwitch.short ESC.InverseSum.primitive ESC.InverseSum.balanced \
    ESC.ElevenRescue.fixed_same ESC.ElevenRescue.marks ESC.ElevenRescue.lift_mark \
    ESC.ElevenRescue.two_roots ESC.ElevenRescue.neutral89 ESC.ElevenRescue.label37 \
    ESC.ElevenRescue.label47 ESC.ElevenRescue.label683 ESC.ElevenRescue.label23 \
    ESC.RootLimit.alternative ESC.RootLimit.bound ESC.RootLimit.finite \
    ESC.FiniteEscape.Positive.mul ESC.FiniteEscape.Positive.pow ESC.FiniteEscape.prime_square \
    ESC.FiniteEscape.seed ESC.FiniteEscape.Positive.no_opposite ESC.FiniteEscape.Positive.no_completion \
    ESC.FiniteEscape.exclude ESC.FiniteEscape.no_norm ESC.GlobalCover.gap \
    ESC.GlobalCover.same_bin ESC.GlobalCover.count ESC.GlobalCover.obstruction \
    ESC.GlobalCover.available_of_rows ESC.PointwiseMoment.noSquare ESC.PointwiseMoment.lower \
    ESC.SurfaceDescent.step ESC.SurfaceDescent.unbounded ESC.SurfaceDescent.exceptional \
    ESC.SurfaceDescent.Lift.dual ESC.SurfaceDescent.Lift.prime ESC.TwoModuli.gcd_dvd \
    ESC.TwoModuli.lift_pair ESC.TwoModuli.encode ESC.TwoModuli.count \
    ESC.VariableForm.transfer ESC.VariableForm.block ESC.VariableForm.linked \
    ESC.VariableForm.Linked.admissible ESC.VariableForm.block_dual \
    ESC.SplitPrime.bound ESC.SplitPrime.first ESC.SplitPrime.supply \
    ESC.SplitPrime.ClassHit.quick ESC.SplitPrime.ClassHit.square ESC.SplitPrime.bounded_iff \
    ESC.SplitPrime.complete ESC.TwoModuli.split \
    ESC.Origins.Seed.canonical ESC.Origins.Seed.solve ESC.Origins.Seed.lift_iff \
    ESC.Origins.Seed.target_gcd ESC.Origins.Seed.sign ESC.Origins.Seed.nonsquare \
    ESC.Origins.Seed.target_sign ESC.Origins.normalize ESC.Origins.Seed.transfer \
    ESC.Origins.incoming_iff ESC.Origins.Incoming.smaller ESC.Origins.source_of_tight \
    ESC.Origins.exact ESC.Origins.conjecture_iff \
    ESC.Exchange.exchange ESC.Exchange.Route.auxiliary ESC.Exchange.Route.solve \
    ESC.Exchange.via_of_tight ESC.Exchange.exact \
    ESC.Move.residues ESC.Move.cost ESC.Move.change \
    ESC.Reuse.blocked ESC.Reuse.unbounded ESC.DoubleSign.exclusion \
    ESC.DoubleSign.overlap ESC.DoubleSign.paired ESC.DoubleSign.progression \
    ESC.GlobalMark.pair_bound ESC.GlobalMark.stage ESC.GlobalMark.survives \
    ESC.ParityMove.move ESC.ParityMove.miss ESC.ParityMove.flip \
    ESC.ParityMove.ordered \
    ESC.Exchange.leastTarget_dvd_iff ESC.Exchange.leastTarget_mono ESC.Exchange.Marked.attain \
    ESC.Exchange.marked_iff_minimum ESC.Exchange.transfer_iff ESC.Exchange.no_transfer_of_dvd \
    ESC.Exchange.descend_of_factor ESC.Exchange.descent_541 ESC.Exchange.root_class \
    ESC.Exchange.no_double_label ESC.Exchange.Marked.unique \
    ESC.Hinge.source ESC.Hinge.reflect ESC.Hinge.split \
    ESC.Hinge.eight ESC.Hinge.force ESC.Hinge.pair_sign \
    ESC.Hinge.exact ESC.Hinge.solve ESC.ResidualMark.Signed.sol \
    ESC.ResidualMark.factor ESC.ResidualMark.decode ESC.ResidualMark.thin \
    ESC.ResidualMark.signs ESC.ResidualMark.Row.marked ESC.ResidualMark.Need.sol \
    ESC.ResidualMark.of_via ESC.ResidualMark.exact ESC.ResidualMark.conjecture_iff \
    ESC.SquareRow.direct ESC.SquareRow.reflected ESC.SquareRow.Base.square \
    ESC.SquareRow.Hit.sol ESC.SquareRow.exact ESC.SquareRow.conjecture_iff \
    ESC.FreeRow.no_one ESC.FreeRow.singular_linear ESC.FreeRow.singular_square \
    ESC.FreeRow.regular_linear ESC.FreeRow.solve ESC.FreeRow.one_copy \
    ESC.FreeRow.At.sol ESC.FreeRow.diagonal ESC.FreeRow.of_tight \
    ESC.FreeRow.exact ESC.FreeRow.conjecture_iff ESC.ReflectMark.Pair.involutive \
    ESC.ReflectMark.Pair.short ESC.ReflectMark.Pair.one ESC.ReflectMark.Pair.two \
    ESC.ReflectMark.reflected_iff ESC.ReflectMark.short_iff ESC.ReflectMark.either_iff \
    ESC.ReflectMark.offset_iff ESC.ReflectMark.Reflected.solve ESC.ReflectMark.Pair.div_injective \
    ESC.ReflectMark.reciprocal_iff ESC.ReflectMark.supply ESC.ReflectMark.exact \
    ESC.ReflectMark.conjecture_iff ESC.WordMove.row ESC.WordMove.supply \
    ESC.WordMove.force ESC.JointRow.windows ESC.JointRow.reflected_of_miss \
    ESC.JointRow.force ESC.JointRow.direct_square ESC.JointRow.reflected_factor \
    ESC.JointRow.rescue ESC.JointRow.example59 ESC.PrimeSupply.largest \
    ESC.PrimeSupply.height ESC.CarryPrime.transport ESC.CarryPrime.cost \
    ESC.CarryPrime.excluded ESC.CarryPrime.neither ESC.CarryPrime.control \
    ESC.Numerator.read ESC.Numerator.write ESC.Numerator.Three.multiple \
    ESC.Numerator.criterion ESC.Numerator.prescribed ESC.Numerator.Three.scale \
    ESC.Numerator.larger_iff ESC.Numerator.conjecture_iff \
    ESC.RemainderPair.expand ESC.RemainderPair.solve ESC.RemainderPair.of_tight ESC.RemainderPair.conjecture_iff \
    ESC.Ternary.energy ESC.Ternary.deficit ESC.Ternary.average ESC.Ternary.roots ESC.Ternary.complete \
    ESC.NegativeOffset.sol_iff ESC.NegativeOffset.conjecture_iff ESC.NegativeOffset.example1129 ESC.NegativeOffset.example2521 \
    ESC.Refinement.Path.sound ESC.Refinement.equalParts ESC.Refinement.complete ESC.Refinement.four ESC.Refinement.conjecture_iff \
    ESC.GaussianPaths.frame_iff ESC.GaussianPaths.forced \
    ESC.HalfPivot.peel ESC.HalfPivot.pair_iff ESC.HalfPivot.route \
    ESC.HalfPivot.example_small ESC.HalfPivot.example_large ESC.HalfPivot.ordinary \
    ESC.MixedFrame.root_iff ESC.MixedFrame.solve ESC.MixedFrame.of_tight \
    ESC.MixedFrame.conjecture_iff ESC.MixedFrame.at_87481 ESC.MixedFrame.split_cost \
    ESC.MixedFrame.inverse_cost ESC.MixedFrame.separation ESC.MixedFrame.redundant ESC.MixedFrame.at_225289 \
    ESC.PrimeSeed.centered ESC.PrimeSeed.other ESC.PrimeSeed.supply \
    ESC.ScaledFrame.root_iff ESC.ScaledFrame.solve ESC.ScaledFrame.fromProduct \
    ESC.ScaledFrame.residue ESC.ScaledFrame.makeRow ESC.ScaledFrame.start \
    ESC.ScaledFrame.finish ESC.ScaledFrame.first ESC.ScaledFrame.at_225289 \
    ESC.ScaledFrame.at_2457529 ESC.ScaledFrame.at_124138249 ESC.PairedNorm.prime \
    ESC.PairedNorm.mul ESC.PairedNorm.confined ESC.PairedNorm.frame \
    ESC.PairedNorm.split ESC.PairedNorm.conjecture_iff ESC.PairedNorm.outside \
    ESC.Directed.Tree.dvd ESC.Directed.Tree.expand ESC.Directed.grow \
    ESC.Directed.criterion \
    ESC.RatioTransfer.read ESC.RatioTransfer.move ESC.RatioTransfer.solve ESC.RatioTransfer.family ESC.RatioTransfer.escape \
    ESC.TwoReturns.force ESC.TwoReturns.bound ESC.TwoReturns.second ESC.TwoReturns.example69001 \
    ESC.LongRemainder.unique ESC.LongRemainder.test ESC.Neighbor.separate ESC.LongRemainder.solve ESC.LongRemainder.sol_iff ESC.LongRemainder.conjecture_iff \
    ESC.Reserve56.prime_of_neg ESC.Reserve56.hit_iff ESC.Reserve56.force \
    ESC.ReserveCover.select ESC.ReserveCover.force ESC.ReserveCover.example9601 \
    ESC.ReservePrime.swap ESC.ReservePrime.signs ESC.ReservePrime.reserve \
    ESC.ReservePrime.sol_iff ESC.ReservePrime.conjecture_iff ESC.ReservePrime.example8803369 \
    ESC.NormOrientation.change ESC.NormOrientation.finish ESC.NormOrientation.force \
    ESC.NormOrientation.five ESC.NormOrientation.six ESC.NormOrientation.example30241 \
    ESC.NormOrientation.example171049 \
    ESC.SeedMatch.extract ESC.SeedMatch.assemble ESC.SeedMatch.force \
    ESC.SeedMatch.example21079081 \
    ESC.NormReroute.criterion ESC.NormReroute.solution ESC.NormReroute.reroute \
    ESC.NormReroute.single ESC.NormReroute.example2521 \
    ESC.RadixPair.first ESC.RadixPair.lift ESC.RadixPair.offset \
    ESC.RadixPair.transpose ESC.RadixPair.example108649 \
    ESC.SmallComplement.symbol ESC.SmallComplement.small ESC.SmallComplement.solve \
    ESC.PlacePacking.count ESC.PlacePacking.force ESC.PlacePacking.square \
    ESC.PlacePacking.example98641 \
    ESC.TwoResidues.trial_iff ESC.TwoResidues.inverse ESC.TwoResidues.flip \
    ESC.TwoResidues.row ESC.TwoResidues.replace120121 \
    ESC.NormRotation.negative ESC.NormRotation.supply ESC.NormRotation.collision \
    ESC.NormRotation.fresh ESC.NormRotation.triple ESC.NormRotation.seed \
    ESC.NormRotation.available ESC.NormRotation.example51769 ESC.NormRotation.example1194769 \
    ESC.PointwiseStrategy.cancel ESC.PointwiseStrategy.force_even \
    ESC.GapStrategy.restrict_pair ESC.GapStrategy.classify ESC.GapStrategy.force \
    ESC.GapStrategy.seven ESC.GapStrategy.coupled \
    ESC.FullExclusion.positive ESC.FullExclusion.first ESC.FullExclusion.bridge \
    ESC.FullExclusion.reflected ESC.FullExclusion.example8761 \
    ESC.SignStrategy.mul_mod ESC.SignStrategy.residue_one ESC.SignStrategy.character \
    ESC.SignedShift.half ESC.SignedShift.reflection \
    ESC.ShortLink.shared ESC.ShortLink.bound ESC.ShortLink.mixed \
    ESC.AllColumns.normalize ESC.AllColumns.bound ESC.AllColumns.plus \
    ESC.AllColumns.minus ESC.AllColumns.mixed \
    ESC.DualWindow.direct ESC.DualWindow.reciprocal ESC.DualWindow.direct_iff \
    ESC.DualWindow.reciprocal_iff ESC.DualWindow.both ESC.DualWindow.cover31 \
    ESC.DualWindow.both31 \
    ESC.DyadicSupport.quotient ESC.DyadicSupport.dilate ESC.DyadicSupport.descend \
    ESC.DyadicSupport.scale_iff ESC.DyadicSupport.extract ESC.DyadicSupport.halves \
    ESC.DyadicSupport.of_match ESC.DyadicSupport.solve ESC.DyadicSupport.conjecture_iff \
    ESC.DyadicSupport.strip \
    ESC.NormDescent.supply \
    ESC.ProjectiveTensor.positive ESC.ProjectiveTensor.product ESC.ProjectiveTensor.force \
    ESC.ProjectiveTensor.progression ESC.ProjectiveTensor.mixed \
    ESC.PivotPath.primitive ESC.PivotPath.concentrate ESC.PivotPath.bridge \
    ESC.PivotPath.single ESC.PivotPath.buckets \
    ESC.FareyTransfer.product ESC.FareyTransfer.small ESC.FareyTransfer.classify \
    ESC.VariableCenter.obstruction ESC.VariableCenter.reciprocal ESC.VariableCenter.direct \
    ESC.SharedLabel.Row.transfer ESC.SharedLabel.Row.nonzero ESC.SharedLabel.Row.hit \
    ESC.SharedLabel.Link.left ESC.SharedLabel.Link.transport ESC.SharedLabel.force \
    ESC.SharedLabel.odd ESC.SharedLabel.triangle ESC.SharedLabel.Entry.balance \
    ESC.SharedLabel.det_force ESC.SharedLabel.control ESC.SharedLabel.parity \
    ESC.SharedLabel.modular ESC.SharedLabel.face \
    ESC.MarkedSpectrum.extract ESC.MarkedSpectrum.solve ESC.MarkedSpectrum.miss \
    ESC.MarkedSpectrum.control ESC.MarkedSpectrum.cross ESC.MarkedSpectrum.balanced \
    ESC.ForbiddenPair.same_label ESC.ForbiddenPair.quick ESC.ForbiddenPair.exclude \
    ESC.InverseCenter.cover ESC.InverseCenter.Window.opposite ESC.InverseCenter.opposite \
    ESC.InverseCenter.solve ESC.InverseCenter.exact \
    ESC.FareyPath.quick ESC.FareyPath.exact ESC.FareyPath.lifts \
    ESC.FareyPath.inside \
    ESC.AdelicPair.balance ESC.AdelicPair.unit ESC.AdelicPair.local_iff \
    ESC.AdelicPair.common ESC.AdelicPair.odd_iff \
    ESC.TensorHeight.rank ESC.TensorHeight.product ESC.TensorHeight.local_or \
    ESC.TensorHeight.force ESC.TensorHeight.force_power ESC.TensorHeight.factor \
    ESC.TensorHeight.chain \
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
  # The two checkers read the completed export independently.
  lake env leanchecker --from-export "$tmp/proofs.jsonl" &
  kernel_pid=$!
  nanoda_status=0
  lake env nanoda_bin scripts/nanoda.json < "$tmp/proofs.jsonl" || nanoda_status=$?
  wait "$kernel_pid"
  if (( nanoda_status != 0 )); then exit "$nanoda_status"; fi
fi
