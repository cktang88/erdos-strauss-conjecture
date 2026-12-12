# Ranked work queue

Updated December 11, 2026, 10:58 p.m. Chicago. [State](STATE.md) · [Open implication](research/Pointwise.md) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Active change of direction

The [first test](research/Blind.md) below has finished. The first simultaneous miss is 729242089. Retire the exact-divisor plus two-remainder search as a universal route. The [new test](research/Neighbors.md) recovers all four misses. Check this separately, and keep testing unrestricted Type I and Type II. The six researchers have exchanged work for independent review.

## Strategy assessment

**Before this round** the proof reduced the search to $22ua<p$ but supplied no witness at a prime failing Type II. We paused constant improvements and assigned six investigations of existence, transfer and obstruction. **After this round** the [division rules](research/Remainder.md) start from $p$ and produce witnesses on the previous misses. They still require a divisor in a particular residue class. The bound on the number of counterexamples has not changed here.

We were spending too much time on the consequences of *having* a solution. Further descent and transport work must explain where a starting point comes from. Run the first two tests below in parallel. Reserve work for a different proof strategy even if the current tests continue passing. A fresh theorem forcing a hit or providing a new obstruction gets priority over another finite record.

## Next assignments

| Rank | Question | Decisive test and stopping condition |
|---|---|---|
| 1 | Do the [two division rules](ESC/Remainder.lean) plus exact divisors have a structural blind spot? | Try to defeat both signs at once. Target few successful offsets and many repeated pairs. The [first targeted test](research/Remainder.md) at $M=6L$ with prime $L$ left 16 exact-divisor misses, all recovered by the lower rule. Broaden the structure of $M$ and control the number of small remainders. Verify a miss by direct factorization. A single miss retires universal coverage by this menu. Increasing the bound by itself earns no priority. |
| 2 | Can Type II failure force a divisor for the rules? | Use the [inverse condition](research/reviews/Remainder.md) to count distinct pairs, including common factors $g$. For each $j$, compare divisors of $ak+u$ and $ak-u$ from the two neighboring multiples against forbidden Type II classes. Require an inequality that excludes zero hits at **one fixed** $p$. Test $p=16267729$ and the four upper cases. Stop if the count only bounds a hypothetical witness or averages over $p$. |
| 3 | Can a contradiction use the complete Type II hypothesis without restricting $j$? | For every $h>0$, failure forbids $p+4r$ divisible by $4h-1$ with $r\mid h^2$. Couple this with the complementary $4pw+1$ condition and both fixed tests. Seek a factor outside the divisors of $M$. At 16267729 both $h=18$ and the fixed $j=5$ work despite all exact-divisor misses. Reject an argument reducing a successful modulus to its prime factors. |
| 4 | Can solutions be obtained from a smaller input using two changed terms? | Test the [composite sources](research/reviews/Lift.md) for 1201. The construction with $q=3M+1$ asks for a two-term expansion of $3/q$. Derive the exact obstruction and see if it gives an independent branch. Reject a construction equivalent to one already tested, or one that assumes a particular unknown source triple. |
| 5 | Does divisor growth across *several* denominators force the right positions? | Analyze unselected large factors and their actual residues in [blocks](research/reviews/Blocks.md). A count of large factors can be inflated arbitrarily. Require a relation between different denominators that survives deleting factors congruent to 1. Test against 944329, where the old growth tests are inconclusive. |
| 6 | Is there a genuinely different analytic route? | Search for a pointwise estimate or a transfer retaining both variable denominators, starting with the divisibility condition in [Strategy](research/Strategy.md). Check if the predicted main term beats the error after duplicates. Keep the [adaptive construction](research/Adaptive.md) as a stress test. Distinguish the fixed-number sieve argument from the Dickson assumption for a growing range. |

## Results of the six investigations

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
