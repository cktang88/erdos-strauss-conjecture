# Project state

**Open as of December 11, 2026, 10:58 p.m. Chicago.** [Ranked work queue](WORKQUEUE.md) · [Precise remaining implication](research/Pointwise.md) · [Literature and scan history](research/Literature.md) · [Reviews](research/reviews)

## Current result

[Four counterexamples](research/Blind.md) now rule out the exact-divisor plus two-remainder proposal. These are solvable primes. [Direct factorization](research/reviews/Blind.md) verifies the failure of the restricted search. [Subtracting the neighboring forms](research/Neighbors.md) supplies a third rule. The priority has moved to unrestricted solutions.

## Strategy check

We started with a sharper bound and no mechanism forcing existence. The six investigations ruled out several ways of converting an existing solution into a new one. In particular, [scaling multiples](research/Strategy.md) repeats old congruences and [transport](research/Transport.md) needs a starting witness. Further work on either route requires a new source of witnesses.

The [two remainder constructions](research/Remainder.md) now start from the input alone. They recovered the 42 misses of a restricted search on the finite sample below $10^8$. The open step is proving a hit at an arbitrary prime. A [review](research/reviews/Remainder.md) shows that the rules omit some valid pairs and can generate others more than once. The next test is to look for an input missed by both rules and the exact-divisor test, while separately seeking a consequence of *complete* Type II failure that would force an admissible factor. The [queue](WORKQUEUE.md) gives stopping conditions and competing approaches.

## Current proof target

The shortest statement to work on is [`ESC.Pointwise`](ESC/PairBound.lean). For a prime $p=4M+1$ surviving the four initial offset exclusions, with no Type II solution and with the divisor-count restrictions in [Focus](ESC/Focus.lean), find positive $u,a,s$ satisfying

$$
\gcd(u,a)=1,\quad 22ua<p,\quad ua\nmid M,\quad
19\le s<p,\quad s\mid ap+u,\quad 4ua\mid s+p.
$$

`conjecture_iff_pointwise` proves both implications. **No argument yet forces a hit at every such prime.** No prime satisfying all the hypotheses has been exhibited here. A different route would be to exclude all remaining primes by proving Type II always succeeds.

## Top-down Lean map

| File | What it establishes |
|---|---|
| [Statement](ESC/Statement.lean) and [Equivalence](ESC/Equivalence.lean) | The rational conjecture reduces to primes and is equivalent to the strict-denominator problem for $n>2$. |
| [Mordell](ESC/Mordell.lean), [Eleven](ESC/Eleven.lean), [Fifteen](ESC/Fifteen.lean) | Exact tests through offset 16. Outside the all-square case at 11 there are exactly two exceptional prime factors. At a Mordell prime, any success at 15 gives both types. |
| [Completion](ESC/Completion.lean), [Search](ESC/Search.lean), [AttackTree](ESC/AttackTree.lean) | Pointwise finite decision and exact divisor criteria. For $p=4M+1$ the progression search has at most $3M(\lfloor\log_2 M\rfloor+2)$ slots. |
| [Transfer](ESC/Transfer.lean) and [TwoShift](ESC/TwoShift.lean) | Two tests with $3i^2\le M$ detect all Type II solutions at residual primes. An equivalent third-row formulation trades two cutoffs against a factorization of $4pw+1$. |
| [Remaining](ESC/Remaining.lean), [Squarefree](ESC/Squarefree.lean), [Windows](ESC/Windows.lean), [Rank](ESC/Rank.lean) | The alternative target `Missing` asks for a squarefree nonresidue and two divisibilities. Four adjustable Type I searches are complete under $5p^3\le8SEB^2C$. Three searches suffice at fixed $d$. |
| [Saturation](ESC/Saturation.lean), [Rotation](ESC/Rotation.lean), [Linear](ESC/Linear.lean) | Failure limits the number and growth of divisor residues. Type II failure prevents exchanging divisors across a Type I factorization and permits a coprime normalization. |
| [Focus](ESC/Focus.lean), [Endpoints](ESC/Endpoints.lean), [PairBound](ESC/PairBound.lean) | The Type I test starts at 19. A bound $L$ for the first nonresidue gives $2Lua<p$, in particular $22ua<p$. [UnitSquare](ESC/UnitSquare.lean) gives $58ua<p$ on the unit-square branch modulo 892371480. |
| [FirstPair](ESC/FirstPair.lean), [FirstMiss](ESC/FirstMiss.lean), [FirstExchange](ESC/FirstExchange.lean), [Reverse](ESC/Reverse.lean) | At a first missing product $q=4j-1$, complete Type II failure excludes $(q,1)$ and leaves a proper divisor test at $(1,q)$. The explicit factorial progression always enters Type II. |
| [Split](ESC/Split.lean), [Remainder](ESC/Remainder.lean) | Exact split for $a(u+a)\mid M$. Two sufficient tests from dividing $M$ by $j$ recover solutions outside the exact-divisor search. |
| [Transport](ESC/Transport.lean), [Multipliers](ESC/Multipliers.lean), [Lift](ESC/Lift.lean), [Amplify](ESC/Amplify.lean) | Cross-pair moves and their limits, prime-cube obstruction, rigidity between prime inputs and exact duplication of scalable events. |
| [Blocks](ESC/Blocks.lean), [Adaptive](ESC/Adaptive.lean) | Character bound, removable factors and local residue exclusions. The analytic arguments in the [adaptive note](research/Adaptive.md) are outside Lean. |
| [Disproof test](ESC/AttackTree.lean) | A residual prime with `primeSearch p = false` is necessary and sufficient for a disproof. [Endpoints](ESC/Endpoints.lean) gives the equivalent exhaustive pair-search formulation. |

## Latest evidence and limits

* [First-product tests](research/FirstPair.md) distinguish 131041 and 241921 despite identical initial congruences and five offset failures. Both have Type II elsewhere. At 16267729, [direct enumeration](research/reviews/Complementary.md) rejects all 162 pairs with product dividing $M$. Lean checks a successful pair $(5,43)$ from $M=11\cdot369721+1$.
* [Independent numerical checks](research/reviews/Remainder.md) on primes below $10^8$ give 11,250 survivors through offset 15. The exact-divisor search hits 11,208. Using lower multiples of $j$ adds 38, then upper multiples add 4. This is a test of the proposed search only. Neither this count nor the search's universal success is a Lean theorem.
* In the [finite sample](research/Remaining.md), 2,681 primes below $10^7$ survive offsets 3, 7 and 11. Of these, [949 succeed at 15](research/Fifteen.md), leaving 1,732. All 2,681 pass the complete Type II test. Adding [the third row](research/TwoShift.md) lowers the first successful index at 2,240 inputs and lowers the sample maximum from 27 to 15. Factoring costs are excluded from this index comparison.
* At [102298249](research/reviews/Endpoints.md) all three Type II searches miss through index five. The coefficients 23, 37, 43 all fail and the fourth squarefree nonresidue 46 succeeds. Type II succeeds at six. At [944329](research/reviews/Focus.md) all the density and growth inequalities hold despite 64 successful offsets. These are computational tests, with separate reproductions.
* [The latest source checks](research/ClaimsUpdate.md) found no correction to the assumption in the Auro Zera file. Its [fixed search](research/reviews/Claims.md) fails at $165199609=12853^2$. [Examples](ESC/Examples.lean) verifies a strict solution there. [The G7 review](research/reviews/UnitSquare.md) distinguishes the unit squares from the other 2,723 excluded residues.
* [Barriers](ESC/Barriers.lean) constructs arbitrarily large solvable primes whose squares miss any given initial segment of offsets. Both inputs defeat the fixed search rectangle. This does not prove unbounded first offsets for prime inputs.

## Verification record

Lean 4.36.0 and pinned Mathlib. [The check script](scripts/check.sh) built the library, ran [Audit.lean](Audit.lean) over **1,127 theorem declarations across 46 local modules** including private and generated ones, and rechecked the numerical examples. Only `propext`, `Quot.sound` and `Classical.choice` were allowed. No GRH assumption was used.

With `--replay`, Lean's kernel and Nanoda accepted the exported central results and their transitive dependencies. Nanoda reported **74,189 declarations** with no errors. This count includes library dependencies. The export list is explicit in the script. An earlier parallel whole-directory replay crashed and another checker could not read this toolchain's headers. The successful runs used `leanchecker --from-export` and `nanoda_bin`. Replaying an equivalence checks the reduction, leaving its open proposition to be proved.

Each of the six assignments in the latest round received a separate [agent review](research/reviews). These are internal reviews. External projects are attributed individually, with inspection and local builds distinguished.

## Resume

Fetch the latest `main` and preserve local work. Compare new primary sources with the last scan before choosing tasks. For each proposed improvement identify the precise remaining implication and test its boundary cases. Keep separate reviews, run `scripts/check.sh` and use `scripts/check.sh --replay` after central changes. Update this state and the queue before pushing reviewed work.
