# Ranked work queue

Updated December 11, 2026, 11:48 p.m. Chicago. [State](STATE.md) · [Current implication](research/Leaves.md) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Strategy assessment

**Paused after review.** The previous queue asked how to use simultaneous failure at one prime. Two pieces now work together. A shared negative prime at equal offsets gives Type II, so a solution at a remaining prime gives a *strictly shorter* offset. Taking the smaller offset gives the bound $dt^2<p^2$ on either row. This cuts down the exact search, but gives no lower bound on its number of hits. We have no example satisfying all five hypotheses of `Core`.

The useful test for a new idea is whether it **forces a first hit** or rules out joint failure on an explicit class. Moving from one known solution to another misses this step. The [least nonresidue](research/reviews/Negative.md), a [common cutoff](research/Prefix.md), and [descent preserving a particular prime](research/LargeK.md) have all failed. Retire those versions.

## Priorities on resumption

| Rank | Goal | First test and stopping rule |
|---|---|---|
| 1 | Force the [shorter reciprocal root](ESC/Leaves.lean) under failure of the first row. | In the forward construction retain $sv=ap+u$ and $\gcd(a,u)=1$. Prove $a<v$, $\gcd(a,v)=1$ and $pt+1=4dav$. Then test unitary divisors $a$ of $(pt+1)/(4d)$ with $t\mid a+v$. Deriving a test from a solution only proves necessity. Seek a reason such a divisor must exist. |
| 2 | Separate the two classes of $p\bmod5$ using the [small reciprocal offsets](ESC/SmallK.lean). | Compose the checked factor extraction, exceptional and joint-five lemmas with the root definition. Require $t\ge19$ for class 4 and split off $t=11$ for class 1. Formalize the [four allowed residues](research/reviews/Leaves.md) of $a$ at 11. A proof still needs the large branch if 11 misses. |
| 3 | Force a hit by changing rows while keeping a second negative factor. | [1998049](research/reviews/SecondPrime.md) stalls on all 19 reachable offsets in the decreasing reciprocal search. The switch from $K_{503}$ to $X_{51}$ via 53 succeeds. Test all decreasing switches before proposing a descent. Require a starting index from [factor supply](ESC/SecondPrime.lean) and strict progress at every miss. |
| 4 | Use [links](research/Link.md) from two failed reciprocal rows to force a target sum. | Prove overlap with the required residue at the common fixed offset, beginning with 944329 at 47. [Distinct positions](research/DistinctRows.md) constrain spacing. Mere overlap or an arbitrary shared factor is insufficient. |
| 5 | Test the [ratio union](research/Union.md) against simultaneous valuation obstructions. | Explain why the extra supplied prime rescues the least-prime misses, or give a failure with full divisor enumeration. Keep this criterion separate from [Negative](research/Negative.md), which chooses a different denominator for Type I. |
| 6 | Recheck changed primary proofs for a pointwise mechanism. | Test transfers against the [finite-field obstruction](research/PointwiseScan.md). Require a bound that excludes a single exception or a new interaction across rows. Reopen issue 3952 only if the proof dependency changes. |

Before work resumes compare primary revisions. For every open implication list its hypotheses, checked children and missing step. Reassess the ranking when a test fails and have another agent review each completed assignment.

## Latest outcomes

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
