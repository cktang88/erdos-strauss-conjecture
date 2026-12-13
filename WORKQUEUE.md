# Ranked work queue

Updated December 12, 2026, Chicago. [State](STATE.md) · [Current implication](research/Encounter.md) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Strategy assessment

**The six parallel assignments, follow-up proofs and independent reviews are complete.** The conjecture is open. No example satisfying [Core](ESC/Leaves.lean) is known here. On the next pass first check for a new pointwise theorem, then try to use simultaneous failure of all Type II tests. Measure progress by the failure patterns eliminated for arbitrary inputs.

The [two-week review](research/OpenAIReview.md) changed the priority. The inverse rectangle gives a large supply of pairs per prime on paper, but the [upper bound](research/Dedekind.md) shows only a vanishing fraction can work. Passing to the [norm criterion](research/NormDivisor.md) lets us use every divisor with no ordering condition. This is a checked equivalence. A search limited to safe primes is only sufficient.

* Stop expanding the five large-prime tests as a standalone search. The [formal restriction](research/GIndex.md) helps to analyze these witnesses but the [finite survey](research/Sweep.md) missed 1,253 inputs. The first Type II rescues often used indices 5 and 6.
* Retire bare subgroup generation. [Every eligible safe-prime example](research/SafePrime.md) generates the whole possible group, but just 668 of 4,545 have a match. Of those, 484 work without full coverage of the odd classes. The actual multiplicities and the location of the target matter.
* Hold off on sharper factor cutoffs unless they feed an existence argument. The [new cutoff](ESC/Frontier.lean) removes none of the analytically supplied pairs. Conditional [height bounds](research/Heights.md), [fixed-support estimates](research/Periods.md) and [ordered log weights](research/Schanuel.md) do not control the missing residues. The [marked tables](research/ArithmeticTensor.md) need a common identification of their input indices.

## Ranked next assignments

| Rank | Goal | First test and stopping rule |
|---|---|---|
| 1 | Break the [exception lists at 11](research/SafePrime.md) using simultaneous failures. | Under Core with $J(11,p)=-1$, deduce the two targets and remove $15$ from $p^2+44$. Formalize avoidance of the four forbidden subproducts, length-six reduction and the exact short lists. Test each against failure at 19 and 23, then the full dual condition. Keep arbitrary factors $1\bmod44$ and the unbounded pure 23 family. Require a forced rescue or a counterexample to the proposed implication. |
| 2 | Force just the target at other safe primes. | Formalize the [involution on distinct residues](research/reviews/SafePrime.md). At $q=23$ isolate the 133 matches with incomplete support. Seek a parity change forced by another failed offset or norm sharing a prime factor. Counting divisors with multiplicity or checking only the generated group loses the criterion. |
| 3 | Change $d,u$ while carrying a specific obstruction. | For $N=p^2+4du^2$ first restrict chains of matching divisors using the [review](research/reviews/NormDivisor.md). For two values $n_i=d_i u_i^2$ any shared prime divides $4(n_1-n_2)$. Use this to prescribe a small shared divisor and derive the remaining target after dividing it out. Test switches on all 68 misses at 11. Stop if the new modulus loses the promised divisor or mismatches the remaining residue. |
| 4 | Link a norm miss to Type II at a different index. | For each forbidden subproduct modulo 44, keep the factor label and use the [two-row constraint](research/DistinctRows.md) at the offset dividing both affine forms. Check first against 2521 and 8803369. Account for composite dual moduli and require a proof that the index is within the cutoff. The [new positive-parameter theorem](research/Literature.md#december-12-at-851-pm-chicago) cannot supply the sign at a negative inverse without a separate argument. |
| 5 | Obtain a usable product estimate for the [divisor choices](ESC/NormGrowth.lean). | With a fixed number of distinct $n=du^2$ of subpolynomial size, test whether the putative exceptional lists force small radicals in more norms than the [moving-form bound](research/NormDivisor.md) permits. First allow a single large prime in each permitted class. If these models survive, drop the radical argument unless a new residue restriction appears. Keep the external theorem conditional. |
| 6 | Attack sparse hits directly in the [inverse rectangle](research/Dedekind.md). | Expand the indicator of $t\mid a+v$ before counting. Retain $u=(a+v)/t$ and the complementary-factor residue at the same $p$. Test a dyadic sum over several $q,u$ at 534601 and 729242089. A proof needs a pointwise positive lower bound or an explicit Type II rescue. Counting pairs before imposing the congruence is exhausted. |

Before each assignment refresh relevant papers, GitHub, AI proof archives and notebooks against [the last scan](research/Literature.md). Check exact hypotheses, including signs, variable inputs and any assumptions. Seek independent review of completed work. Re-rank if a new implication supersedes a task. Do not reopen the Auro Zera claim without a change to its witness hypothesis or finite search.

## December release follow-up

| Independent reviews | What changed |
|---|---|
| [Norm criterion](research/reviews/NormDivisor.md), [choice growth](research/reviews/Toggle.md), [arithmetic realization](research/reviews/NormGrowth.md), [survey](research/reviews/SafePrime.md) | Lean decodes any target divisor, enforces the joint factor budget and proves a sufficient growth theorem. The exact list and parity criterion are on paper. Six safe primes found matches at 592 of 1,732 inputs. |
| [Inverse rectangle](research/reviews/Dedekind.md), [offset gaps](research/reviews/Periods.md), [optimal Mordell cutoff](research/reviews/Seven.md), [equivalence](research/reviews/Frontier.md) | Lean checks the arithmetic of the rectangle and the strict $+8$ bound, with a counterexample to $+9$ under the local hypotheses. The stronger $+11$ result for the full branch and the analytic pair count are on paper. |
| [Heights](research/reviews/Heights.md), [tensor](research/reviews/ArithmeticTensor.md) | Conditional affine escape and a checked obstruction to separate label permutations. |
| [Orientation](research/reviews/LargeGLean.md), [window](research/reviews/GWindow.md), [indices](research/reviews/GIndex.md), [sweep](research/reviews/Sweep.md) | Five choices, direct least inverse residues, exact cofactor and exclusion of the zero index at the first four marks. |

## Earlier December 12 work

| Reviews | Outcome |
|---|---|
| [Unitary normalization](research/reviews/Unitary.md), [small roots](research/reviews/SmallRoot.md), [two occurrences](research/reviews/Encounter.md), [size bound](research/reviews/PrimeBound.md) | Exact criteria and restricted search, including overlapping factors at 11. At 7561 the same negative prime can be required twice. The cutoff constant 44 cannot be increased to 45 under the local hit hypotheses. |
| [Escapes](research/reviews/Avoid.md), [fresh-factor barrier](research/reviews/FreshBarrier.md), [switches](research/reviews/Switch.md), [external inputs](research/reviews/OpenAITransfer.md) | At least 27 distinct negative primes of size at least 127 per 127 indices. Neither factor count nor radical size forces the target. |
| [Mixing](research/reviews/Mixing.md), [tensor](research/reviews/Tensor.md), [CRT](research/reviews/Fiber.md), [cosets](research/reviews/Cosets.md) | CRT adds 183 inputs in the finite survey. The full family of nontrivial coset excess tests still has a complete miss under the stated local restrictions. |
| [Signed sums](research/reviews/LogScore.md), [lifting](research/reviews/ThreeLift.md) | Explicit conditional injection for ordered prime pairs and unconditional three-adic digit correction. Each needs a starting condition. |
| [Large supplied prime](research/reviews/LargeG.md) | Adeel's general enumeration at $q>6t$ leaves only the inverse orientation with $e=t$. Independent check on 11,465 pairs. The local corollary is on paper. |
| [Dual factor](research/reviews/DualFactor.md), [sieve review](research/reviews/DualSieve.md) | At $t\ge19$ the exact local bound $12z\le(t-1)(t-9)$ is checked, with equality at $t=67$. Sharpness at arbitrarily large offsets is a separate paper argument. |

## Earlier outcomes

| Reviews | Conclusion |
|---|---|
| [Root ordering](research/reviews/Leaves.md), [negative prime choice](research/reviews/Negative.md), [two positions](research/reviews/DistinctRows.md) | Two exact reductions. Equal offsets are excluded under the Type II failure hypothesis. At 2521 neither negative-prime row works with 11. |
| [Small offsets](research/reviews/SmallK.md), [prefix](research/reviews/Prefix.md), [large reciprocal offset](research/reviews/LargeK.md) | Both exceptional patterns can occur locally at 534601. A common $4d^2$ cutoff fails at 1449001. For $p=2479801$ and $q=1069$ no earlier reciprocal hit or fixed hit replaces the one at 7602023 with that $q$. |
| [Second prime](research/reviews/SecondPrime.md), [links](research/reviews/Link.md), [proper cofactor](research/reviews/Crossing.md) | Distinct negative factors and transfers between indices exist. The proper cofactor construction covers an infinite progression. None forces the needed sum at every prime. |
| [Both residues](research/reviews/Change.md), [ratio union](research/reviews/Union.md) | The first possible multiplier for the specified two-coordinate change is 7. The ratio experiment found no union miss in its sample. |
| [Continued fractions](research/reviews/Continuant.md), [amplification](research/reviews/PointwiseScan.md) | Cyclic rotations do not generally preserve the numerator. Separate row symmetries allow too few outputs for the proposed amplification. The asymptotic arguments are on paper. |

## Previous round

| Investigations | Outcome and scope |
|---|---|
| [Blind spots](research/reviews/Blind.md), [neighbors](research/reviews/Neighbors.md), [two small coefficients](research/reviews/Five.md) | Retire the two signed rules plus exact divisors as a covering. The four misses all admit Type II at $(2,1)$. The extra rule has its own failures. |
| [Composite inputs](research/reviews/Composite.md) and [collisions](research/reviews/Collision.md) | Sharing terms requires extra divisibility. At 171292489 the first transfer has $L=98$. Successful windows can lack collisions even when earlier local tests fail. |
| [Two-denominator repair](research/reviews/Repair.md) | Up to the explicit size thresholds these repairs repeat Type II searches. Require a new source of witnesses before reopening. |
| [Coupled blocks](research/reviews/Coupled.md), [simultaneous nonresidues](research/reviews/GlobalII.md), [supplied factors](research/reviews/Supply.md) and [ratios](research/reviews/Ratio.md) | Prepared progressions force hits within each run of 19 in a prescribed interval. The preparation depends on the interval. At 12721 none of the eight supplied primes divides a denominator of any of the 40 solutions up to permutation. |
| [Inverse proof](research/reviews/InverseMordell.md), [complementary divisors](research/reviews/ComplementLift.md) and [decision script](research/reviews/Decide.md) | Exact disjunction for all Mordell primes. The Python arithmetic and storage bounds are paper results. No fixed cap on $g$ is justified. |
| [Normalization](research/reviews/Normalized.md), [Jacobi signs](research/reviews/JacobiRows.md) and [index symmetry](research/reviews/Index.md) | A positive $t$-step with $4g>p$ is redundant. A general fixed-coordinate replacement fails. |
| [Unit quotient](research/reviews/One.md) and [Lean bridge](research/reviews/OneLean.md) | Precisely Elsholtz–Tao Remark 2.5. Adjustable limits with $p+U+R<URT$ suffice for this family. The argument against fixed cutoffs assumes Dickson outside Lean. |

## Prior investigations

| Assignment | Outcome and decision |
|---|---|
| [Transport](research/reviews/Transport.md) | A move at 815809 succeeds across different pairs. At 12721 the local descent stalls above the minimum. Reopen only with starting data independent of a solution. |
| [Multiplier descent](research/reviews/Multipliers.md) | A prime cube supports a hit while its only eligible proper divisor admits no replacement. Drop descent along modulus divisibility alone. |
| [Lifting](research/reviews/Lift.md) | 1201 cannot be reached by retaining two terms from a smaller prime. Composite sources remain possible. |
| [Blocks](research/reviews/Blocks.md) | Neutral prime factors can be arbitrarily numerous. Track their effect on the target residues. |
| [Amplification](research/reviews/Amplify.md) | Directly transferable events at multiples repeat the same congruences. A single-term repair fails in the proved range. |
| [Adaptive shifts](research/reviews/Adaptive.md) | A prescribed finite list can miss in the paper argument. Full simultaneous avoidance in that construction uses Dickson. Lean checks only the local obstructions. |

The [first-product control](research/FirstPair.md) rules out deciding product 11 from the first eleven congruences and five offset failures. The factorial progression always yields Type II. At the least missing $q\equiv3\pmod4$, the orientation $(q,1)$ forces Type II. The other orientation requires a proper divisor. A single product is too restrictive as a stand-alone strategy.

## Checked results and retired shortcuts

| Evidence | Decision |
|---|---|
| [Equivalence](research/Distinct.md) and [completion](research/Completion.md) | A complete decision procedure at one prime is available. Universal success is open. |
| [Four Type I rows](research/Windows.md) and [fixed coefficient](research/Rank.md) | Use the proved adjustable bounds. Do not conflate outer indices with runtime. |
| [Reviewed cutoffs](research/reviews/PairBound.md) | The factor 22 cannot be raised to 23 for **every** linear witness using the six classes alone. The example passes Type II. |
| [Third Type II row](research/reviews/TwoShift.md) | Earlier two-row depth records can have very early third-row hits. The prime 166184929 first passes the old rows at 23 and the factor row at 1. |
| [Offsets 11 and 15](research/reviews/Fifteen.md) | Each exceptional pattern at 11 can survive through 19. A success at 15 always gives Type II at a Mordell prime. |
| [Least nonresidue](ESC/Least.lean) | At 2689, prescribing 13 fails even with the full coefficient range. The unconditional minimum-rank rule is false. |
| [Type II depth](research/TypeII.md) and [transposition](research/reviews/CrossShift.md) | Fixed simultaneous cutoffs fail at arbitrarily large solvable primes. At 2521 no certificate simply reverses. |
| [López](research/reviews/ClaimTest.md) | Comparable divisors suffice, but the shared cutoff from the unrestricted test fails for the restricted search at 2521. |
| [Auro Zera audit](research/reviews/Claims.md) | The fixed rectangle fails. The full Lean claim still depends on an extra axiom. Reopen if the source changes. |

For each assignment record the primary revision, hypotheses and exact scope. Have a different agent try to refute the result. Update [STATE.md](STATE.md) and this queue together when the proof target or the priority order changes.
