# Ranked work queue

December 11, 2026, Chicago. [State and precise open claim](STATE.md) · [Literature](research/Literature.md) · [Review reports](research/reviews). Reorder after each scan by likelihood of reaching every residual prime. A recent result moves up when it addresses an actual missing implication.

## Open or active

| Rank | Question | Next falsifiable test |
|---|---|---|
| 1 | What forces a divisor hit at **each** residual prime? | Attack [Missing](ESC/Squarefree.lean) directly. From the absence of the two short Type II witnesses, force a divisor of $4a^2d+1$ congruent to $-p$ modulo $4ad$ for some squarefree nonresidue $d$. Identify the step that fails for squares. |
| 2 | Can the two bounded searches be shortened without losing solutions? | At [166184929](research/Rank.md) both original Type II rows fail through index 22 and nonresidue ranks one and two fail. Seek a structural link between the length of the failed interval and the least successful rank, or a family defeating any fixed rank. |
| 3 | What does simultaneous failure at 3, 7 and 11 imply about the next admissible denominator? | Use the subgroup restriction at [15](research/Fifteen.md) together with [the two exceptional factors at 11](research/Mordell.md). Determine the exact failure conditions at 19 and identify overlaps between the groups of allowed prime factors. |
| 4 | Can one force a nonresidue with the correct complementary divisor? | At 1201, the factor 101 of 303 passes the character filter but the denominator fails. Identify an additional constraint that excludes this example and prove necessity. |
| 5 | Is a new result relevant to a missing implication? | Search web indexes, papers, GitHub histories, Lean files and notebooks. Compare theorem statements and dates with the [literature notes](research/Literature.md). Reprioritize changed approaches and add verified bridges. |

## Completed checks and retired shortcuts

| Result | Consequence |
|---|---|
| [Equivalence](research/Distinct.md), [Mordell](research/Mordell.md), [completion](research/Completion.md) | Both conjecture formulations reduce exactly to a finite test per residual prime. Universal success is open. |
| [Offset 15](research/Fifteen.md) | Every hit at this offset gives both types at Mordell primes. Any failure of the two complete Type II rows excludes this offset. |
| [Fixed coefficients](research/Rank.md) | The three bounded tests for each $d$ are exact. The rank-three examples preclude extrapolating ranks one or two from partial Type II failure. |
| [Divisor residues](research/Saturation.md) | At 944329 all successful offsets evade the strict half-density criterion even within the generated subgroup. |
| [López](research/ClaimsUpdate.md) | Comparable divisors yield Type II. The two-row cutoff fails for this restricted search at 2521. |
| [Factorization at 11](research/reviews/Eleven.md) | The nonsquare cases have exactly two exceptional prime factors. At 1201, 94441 and 174241 each pattern survives through 19. |
| [Four Type I searches](research/Windows.md) | A weighted product bound gives a complete test with adjustable limits at a fixed prime. Proving a hit for every prime remains open. |
| [Witnesses and depth](research/TypeII.md) | Arbitrarily large solvable primes escape simultaneous fixed bounds on the Type II modulus and the Type I coefficient. |
| [Cross-shift review](research/reviews/CrossShift.md) | At 2521 no certificate reverses, even after changing its branch and divisor. Any new transfer must do more than swap the indices. |
| [Claim review](research/reviews/Claims.md) | The linked fixed rectangle fails, and the full upstream Lean theorem assumes an extra axiom. Revisit if a new revision removes the assumption. |
| [Character review](research/reviews/Character.md) | Fixed offsets fail at solvable prime squares. Negative Jacobi symbols alone are insufficient. |

For each new contribution, record the source revision and mathematical scope, use a separate referee, and check the final declarations. Retain failed attempts when they identify a precise obstruction. Archive duplicate logs.

[Small-coordinate review](research/reviews/Remaining.md) found no gap. The [2689 example](ESC/Least.lean) rules out setting $d$ to the least nonresidue unconditionally on the residual classes. The extra hypothesis of Type II failure remains essential to this line of inquiry.
