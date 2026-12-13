# Ranked work queue

Updated December 12, 2026, Chicago. [State](STATE.md) · [Current implication](research/Encounter.md) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Strategy assessment

**The six assignments and their independent reviews are complete. No assignments are running.** The next claim must either force a first hit from the simultaneous failure hypotheses or refute a proposed forcing mechanism. The [global reduction](ESC/PrimeBound.lean) now includes the offset-11 branch and the prime bound. No example of complete Type II failure is known here.

### Why change direction

* A fresh factor can be too large both to belong to a [short successful row](research/Encounter.md) and to give a [dual hit at its own index](ESC/DualFactor.lean). The first bound is in terms of $p$, the second in terms of $t$. Large factors must be used through other relations.
* At 2636929 every retained hit escapes [all nontrivial subgroup density tests](research/Cosets.md). The [order-three lift](research/reviews/ThreeLift.md) falls under the same obstruction. Both example primes have Type II at index five. Use the consequences of excluding those rescues.
* The [unmarked tensor](research/Tensor.md) loses the arithmetic label. [Schanuel's prime-log consequence](research/Schanuel.md) prevents cancellation across ordered pairs under rational signed weights. It gives no nonvanishing unless one can evaluate the sum without first filtering for witnesses. Defer more changes of representation until there is such a formula.
* [Fixed blocks](research/FreshBarrier.md) with fresh factors and maximal radicals can miss on both rows. Under [Dickson](research/reviews/Switch.md) even cutoffs depending only on the least nonresidue face a stronger obstruction. Retire the corresponding universal coverage proposals. The two arguments have different quantifiers.

## Ranked next assignments

| Rank | Goal | First test and stopping rule |
|---|---|---|
| 1 | Use the [new general residue theorem](research/LargeG.md) together with the dual exclusion. | Formalize the five surviving $(k,a)$ tests on $t=t_0+4\ell j$ when $q>6t$. For $m_0+pj=qh$ they require $a^2h=k(c+x_0j+ti)$. Split off $i=0$ and use the [dual cutoff](ESC/DualFactor.lean) for $q=4u-1$. Measure how often the five tests fail together and which Type II witnesses rescue those primes. Do not infer a match from factor supply. |
| 2 | Force a useful split of the cofactor after extracting a large negative prime. | At $t=t_0+4qj$, write $m_0+pj=rh$. A short hit requires $44j^2<h^2$ for every prime $r$ divided out. Separate escapes whose cofactors violate this from those with $h<p$ that remain. Use $p$-dependent blocks, and require an explicit sum or a [Type II rescue](research/GlobalII.md). Abandon any argument that only counts the fresh primes. |
| 3 | Combine two failed rows at different indices. | Start with the [two-position character constraint](research/DistinctRows.md) and [shared offsets](research/Link.md). Formalize the stronger [prime cutoff](research/reviews/DualFactor.md) and the converse dual congruence. Impose the no-dual congruences on every admissible composite $z$ at both positions. Test the resulting exclusions at the thirteen short hits of 2636929, identifying the specific implication lost when Type II succeeds. Requiring the very same large factor to be a dual modulus everywhere contradicts the cutoff. |
| 4 | Develop a signed count accessible before finding a hit. | Expand the [ordered prime weights](ESC/LogScore.lean) against the [exact character sum](ESC/Mixing.lean), keeping the target label, sizes and complementary divisors. Start with the [additive Fourier average](research/Schanuel.md) over size-eligible divisors and seek a bound across offsets. Test both orientations at 7561 and repeated primes at offset 239. Stop if evaluating any coefficient already requires the complete test. |
| 5 | Seek a structural contradiction to the failure of a digit lift. | [Rigidity](ESC/ThreeLift.lean) says that in the presence of a base pair all complementary divisors equal modulo $s$ remain equal modulo $3s$. Use this across different offsets with a common divisor budget. One-row iteration is exhausted. Check against the 22,085 offsets of the [referee test](research/reviews/ThreeLift.md) and require a new use of complete Type II failure. |
| 6 | Check for a new pointwise input and guard against circular reductions. | Compare revisions to [the latest scan](research/Literature.md). For Schanuel, distinguish signed noncancellation, lower bounds at fixed algebraic inputs and uniform bounds as the input changes. Reopen the Auro Zera claim only if the missing hypothesis or search changes. Independently check the equivalence and hypotheses for any new bridge. |

Before each assignment refresh the relevant primary literature, GitHub and notebook revisions. Keep analytical claims, numerical evidence and Lean proofs distinct. Have another agent review completed work. Re-rank after a failed test.

## Completed in this round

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
