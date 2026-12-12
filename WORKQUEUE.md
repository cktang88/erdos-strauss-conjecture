# Ranked work queue

December 11, 2026, Chicago. [State and precise open claim](STATE.md) · [Literature](research/Literature.md) · [Review reports](research/reviews). Reorder after each scan by likelihood of reaching every residual prime. A recent result moves up when it addresses an actual missing implication.

## Open or active

| Rank | Question | Next falsifiable test |
|---|---|---|
| 1 | What forces a divisor hit at **each** residual prime? | In [AttackTree](ESC/AttackTree.lean), try to prove the second branch under failure of the first. First test the argument on 1201, 2521, 31081 and 141241. Record the precise reason it could not apply to odd squares. |
| 2 | Can the two bounded searches be shortened without losing solutions? | The two Type II indices now have a common square-root cutoff. For Type I, factor the product estimate in Elsholtz–Tao §3 through the linear sieve and seek a pointwise constraint on the remaining branch. |
| 3 | What does simultaneous failure at 3, 7 and 11 imply about the next admissible denominator? | Use the three small nonsquare supports at 11 to bound multiplicities. Test whether any forced prime factor transfers to 15 or 19. Keep the all-square case separate. |
| 4 | Can one force a nonresidue with the correct complementary divisor? | At 1201, the factor 101 of 303 passes the character filter but the denominator fails. Identify an additional constraint that excludes this example and prove necessity. |
| 5 | Is a new result relevant to a missing implication? | Search web indexes, papers, GitHub histories, Lean files and notebooks. Compare theorem statements and dates with the [literature notes](research/Literature.md). Reprioritize changed approaches and add verified bridges. |

## Completed checks and retired shortcuts

| Result | Consequence |
|---|---|
| [Equivalence](research/Distinct.md), [Mordell](research/Mordell.md), [completion](research/Completion.md) | Both conjecture formulations reduce exactly to a finite test per residual prime. Universal success is open. |
| [Witnesses and depth](research/TypeII.md) | Arbitrarily large solvable primes escape simultaneous fixed bounds on the Type II modulus and the Type I coefficient. |
| [Cross-shift review](research/reviews/CrossShift.md) | At 2521 no certificate reverses, even after changing its branch and divisor. Any new transfer must do more than swap the indices. |
| [Claim review](research/reviews/Claims.md) | The linked fixed rectangle fails, and the full upstream Lean theorem assumes an extra axiom. Revisit if a new revision removes the assumption. |
| [Character review](research/reviews/Character.md) | Fixed offsets fail at solvable prime squares. Negative Jacobi symbols alone are insufficient. |

For each new contribution, record the source revision and mathematical scope, use a separate referee, and check the final declarations. Retain failed attempts when they identify a precise obstruction. Archive duplicate logs.
