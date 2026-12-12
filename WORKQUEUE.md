# Ranked work queue

Updated December 11, 2026, 10:32 p.m. Chicago. [State](STATE.md) · [Pointwise target](research/Pointwise.md) · [Source checks](research/Literature.md) · [Reviews](research/reviews)

The hourly scan feeds all six assignments. Rerank when a new result addresses an unresolved implication, changes a verified bound or supplies a real obstruction. Separate finite experiments, external claims and kernel-checked results.

## Decision for this round

The last round shortened the search but never proved existence at a prime that fails the Type II tests. A bound on a witness already in hand cannot fill that gap. Defer new constant optimizations, record searches and isolated small offsets. The active assignments target different ways of producing a witness or ruling out a counterexample.

| Assignment | Decisive test |
|---|---|
| Constructing a first pair | Produce a solution with $ua$ at the first arithmetically possible index on prime progressions where arbitrarily many smaller products are forbidden. Check whether the construction extends to an arbitrary surviving prime. |
| Transport between pairs | Find a move that can start without a Type I witness or a descent with a guaranteed starting point. |
| Multiplier descent | Can a divisor of a successful composite modulus force a Type II hit at a smaller modulus? Test replacement divisors as well. |
| Adaptive nonresidues | Seek an argument for all prime inputs. Stress-test shifts depending on the first nonresidue against simultaneous failure of all three searches. Separate prime-tuple assumptions from unconditional results. |
| Many offsets | Test whether a block of consecutive denominators forces enough usable prime factors to obtain a hit. Track character and multiplicity. |
| Transfer from another input | Test lifting and minimal-counterexample arguments for two different primes. Check shared denominators and any necessary changes. |
| Analytic amplification | Quantify the number of genuinely different witnesses after scaling. Check if the error can ever be smaller than the term giving existence. |

## Previous priorities under review

| Rank | Question | Next test and stopping condition |
|---|---|---|
| 1 | What forces the [short pair](ESC/PairBound.lean) when Type II fails? | For $ua\nmid M$, study divisors of $ap+u$ in class $-p$ modulo $4ua$. Use [exchange disjointness](research/Linear.md) across *different* coprime pairs. A same-pair exchange alone fails at 1201. Require a decreasing parameter or an actual hit. |
| 2 | Can one force a Type II hit from simultaneous failure of the other rows? | Use the [three-row identity](research/TwoShift.md) and the strict cutoff. Analyze the factor pairs of $4pw+1$ outside both original searches. Check the condition $w\mid h^2$ for composite factors and the equality obstruction at $p=5$. |
| 3 | How far does the [unit-square constraint](research/reviews/UnitSquare.md) go? | Split the 142,560 unit-square classes from the 2,723 other exclusions in G7. Derive lower bounds for $d$ in each remaining family and use the actual $ua$ range. The square conditions alone stop at 29, witnessed by 87481. Verify the precise upstream theorem and dependencies before importing any additional sieve. |
| 4 | Can one transfer multiplicative structure between nearby offsets? | Combine the [exceptional factors at 11](research/Mordell.md) with the [subgroup at 15](research/Fifteen.md). Derive an exact criterion at 19. Check whether restrictions on the next two denominators force a shared factor or an exchange. Do not infer a hit at 19 from 11 alone. |
| 5 | Can a rank restriction survive all three Type II searches? | [Rank four](research/reviews/Endpoints.md) is necessary after five simultaneous misses. Compare minimum rank against simultaneous depth, accounting for the third row. Seek a family defeating every fixed rank, or prove a rank bound with the full failure hypothesis. A longer finite record alone cannot justify a cutoff. |
| 6 | Can a structural constraint improve on [support growth](research/Pointwise.md)? | At 944329 even all density and rotation tests pass. Track the position of occupied residue classes inside each multiplication orbit. Look for a condition that recognizes a success there and prove it under reducedness, including composite offsets. |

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
