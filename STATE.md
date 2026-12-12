# Project state

**Open as of December 11, 2026, 11:48 p.m. Chicago.** [Ranked work queue](WORKQUEUE.md) · [Exact inverse test](research/Inverse.md) · [Literature and scan history](research/Literature.md) · [Reviews](research/reviews)

## Current result

**Paused after the assigned work and reviews.** [The current reduction](research/Leaves.md) is checked in both directions. For a prime passing the four offset and divisor-count filters, with no Type II or unit-quotient solution, consider
$$
d\ge11,\quad (d/p)=-1,\quad a>1,\quad 2ad<p,\quad t\equiv3\pmod4,\quad
t^2\le4da^2,\quad t\mid4da^2+1.
$$
If no triple in this range has $19\le t$ and $4da\mid p+t$, **prove some triple has $4da\mid pt+1$**. This is the open implication in [Leaves](ESC/Leaves.lean). The two offsets multiply to $4da^2+1$. Equality of the offsets would give a Type II solution. Selecting the shorter one gives $dt^2<p^2$. No proof forces one of the two divisibilities yet.

The [small-offset theorems](research/SmallK.md) restrict the second branch below 19 to 11 in class $p\equiv1\pmod5$. Their combination with the global equivalence is described [on paper](research/Leaves.md). The [next priorities](WORKQUEUE.md) preserve the distinction between that integration and proving existence.

## Earlier exact criterion

There is also a [Lean equivalence](ESC/InverseMordell.lean) with two tests on primes in the six Mordell classes modulo 840. For each such $p=4M+1$, we need to prove that either the short Type II search passes or for some $0<2g<p$ the least positive inverse pair

$$
r=-p\bmod 4g,\qquad t=r^{-1}\bmod4g,\qquad c=(rt-1)/(4g)
$$

satisfies $c\mid g$ or admits a divisor $a=c+kz$ of $g$ with $k\ge1$, $z\in\{r,t\}$ and $11a\le g$. **The open step is to force at least one event at an arbitrary prime.** The pair exists for every eligible $g$. Its existence says nothing about divisibility. The [derivation](research/Inverse.md) gives explicit denominators.

## Strategy check

We tried to force a solution using exact divisors of $M$ and its neighboring multiples. [Four solvable primes](research/Blind.md) disprove universal coverage by the exact-divisor and two-remainder search, starting at 729242089. Separate [direct factorizations](research/reviews/Blind.md) confirmed all four misses. The [neighboring-multiple rule](research/Neighbors.md) and the inverse test both recover them. The former alone fails at 944329. Further enlargement of this finite menu is low priority.

The inverse test keeps every possibility needed for existence and makes the cost of testing a prime explicit. Neither this equivalence nor the [index descent](research/Index.md) supplies a first hit. The main task is to exclude **joint failure at a single prime**, especially by using constraints on divisors of both affine forms. In parallel, test if the [forced prime factors](research/GlobalII.md) can force an opposite divisor ratio. [12721](research/Supply.md) already excludes using only those factors over the specified short range. See the [queue](WORKQUEUE.md) for tests that would change these priorities.

## Alternative proof target

An alternative equivalent target is [`ESC.Pointwise`](ESC/PairBound.lean). For a prime $p=4M+1$ surviving the four initial offset exclusions, with no Type II solution and with the divisor-count restrictions in [Focus](ESC/Focus.lean), find positive $u,a,s$ satisfying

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
| [Leaves](ESC/Leaves.lean), [Link](ESC/Link.lean), [DistinctRows](ESC/DistinctRows.lean) | Order the linked offsets, exclude equality and recover a solution from either shorter root test. |
| [Negative](ESC/Negative.lean), [SecondPrime](ESC/SecondPrime.lean), [SmallK](ESC/SmallK.lean) | Exact opposite factors with a negative prime. Separate cofactor primes over a short interval. Restrict the first four reciprocal rows. |
| [Crossing](ESC/Crossing.lean), [Union](ESC/Union.lean), [Change](ESC/Change.lean) | Conditional transfers using proper cofactors, a supplied prime at another index or a multiple of the initial modulus. |
| [Continuant](ESC/Continuant.lean), [PointwiseScan](ESC/PointwiseScan.lean) | Fixed-length numerator identities and finite-field constraints on amplification. The asymptotic obstructions are outside Lean. |
| [Inverse](ESC/Inverse.lean), [InverseMordell](ESC/InverseMordell.lean), [ComplementLift](ESC/ComplementLift.lean) | Exact alternative to Type II for all Mordell primes. A lifted divisor has a complementary test in a single residue class. |
| [Index](ESC/Index.lean) and [One](ESC/One.lean) | Upper $t$-steps give lower direct hits. At $c=1$ three bounded searches characterize the family $p=urt-u-r$ of Elsholtz and Tao. |
| [Coupled](ESC/Coupled.lean) and [GlobalII](ESC/GlobalII.lean) | A prescribed progression can ensure a hit in each run of 19 in a chosen interval. Negative prime factors of $p+4di^2$ are distinct for fixed $d$ in the proved range. Neither forces the desired congruences at every prime. |
| [Composite](ESC/Composite.lean), [Repair](ESC/Repair.lean), [Neighbors](ESC/Neighbors.lean) | Exact criteria for two retained terms at specified composite inputs, limits on repairing solutions from multiples, and a sufficient condition from adjacent multiples. |
| [Remaining](ESC/Remaining.lean), [Squarefree](ESC/Squarefree.lean), [Windows](ESC/Windows.lean), [Rank](ESC/Rank.lean) | The alternative target `Missing` asks for a squarefree nonresidue and two divisibilities. Four adjustable Type I searches are complete under $5p^3\le8SEB^2C$. Three searches suffice at fixed $d$. |
| [Saturation](ESC/Saturation.lean), [Rotation](ESC/Rotation.lean), [Linear](ESC/Linear.lean) | Failure limits the number and growth of divisor residues. Type II failure prevents exchanging divisors across a Type I factorization and permits a coprime normalization. |
| [Focus](ESC/Focus.lean), [Endpoints](ESC/Endpoints.lean), [PairBound](ESC/PairBound.lean) | The Type I test starts at 19. A bound $L$ for the first nonresidue gives $2Lua<p$, in particular $22ua<p$. [UnitSquare](ESC/UnitSquare.lean) gives $58ua<p$ on the unit-square branch modulo 892371480. |
| [FirstPair](ESC/FirstPair.lean), [FirstMiss](ESC/FirstMiss.lean), [FirstExchange](ESC/FirstExchange.lean), [Reverse](ESC/Reverse.lean) | At a first missing product $q=4j-1$, complete Type II failure excludes $(q,1)$ and leaves a proper divisor test at $(1,q)$. The explicit factorial progression always enters Type II. |
| [Split](ESC/Split.lean), [Remainder](ESC/Remainder.lean) | Exact split for $a(u+a)\mid M$. Two sufficient tests from dividing $M$ by $j$ recover solutions outside the exact-divisor search. |
| [Transport](ESC/Transport.lean), [Multipliers](ESC/Multipliers.lean), [Lift](ESC/Lift.lean), [Amplify](ESC/Amplify.lean) | Cross-pair moves and their limits, prime-cube obstruction, rigidity between prime inputs and exact duplication of scalable events. |
| [Blocks](ESC/Blocks.lean), [Adaptive](ESC/Adaptive.lean) | Character bound, removable factors and local residue exclusions. The analytic arguments in the [adaptive note](research/Adaptive.md) are outside Lean. |
| [Disproof test](ESC/AttackTree.lean) | A residual prime with `primeSearch p = false` is necessary and sufficient for a disproof. [Endpoints](ESC/Endpoints.lean) gives the equivalent exhaustive pair-search formulation. |

## Latest evidence and limits

* [Full prime search](scripts/decide_prime.py) returns explicit triples. [Independent tests](research/reviews/Decide.md) checked rational equality in both orders on all 22,044 primes below 250,000. The $O(p)$ word-operation and $O(\log p)$ storage bounds are paper arguments. The running time is exponential in input length. The Python program itself is outside Lean.
* [Inverse comparisons](research/reviews/Inverse.md) checked 83,720 lift progressions. Of the 11,250 four-offset survivors below $10^8$, 18 use a lift at their first hit. All also have direct hits at some $g\le10000$. The [unit-quotient analysis](research/One.md) uses Dickson's conjecture only for its obstruction to fixing a coordinate bound. No such assumption enters Lean.
* [The four misses](research/Blind.md) arose among 449,107 four-offset survivors below $8\cdot10^9$. These are computational exclusions of restricted searches. Lean positively checks both [neighboring](ESC/Neighbors.lean) and [direct](ESC/Inverse.lean) witnesses there. [The cofactor calculation](research/Cofactor.md) shows why simply carrying one divisor to a larger index repeats a known test.

* [First-product tests](research/FirstPair.md) distinguish 131041 and 241921 despite identical initial congruences and five offset failures. Both have Type II elsewhere. At 16267729, [direct enumeration](research/reviews/Complementary.md) rejects all 162 pairs with product dividing $M$. Lean checks a successful pair $(5,43)$ from $M=11\cdot369721+1$.
* [Independent numerical checks](research/reviews/Remainder.md) on primes below $10^8$ give 11,250 survivors through offset 15. The exact-divisor search hits 11,208. Using lower multiples of $j$ adds 38, then upper multiples add 4. This is a test of the proposed search only. Neither this count nor the search's universal success is a Lean theorem.
* In the [finite sample](research/Remaining.md), 2,681 primes below $10^7$ survive offsets 3, 7 and 11. Of these, [949 succeed at 15](research/Fifteen.md), leaving 1,732. All 2,681 pass the complete Type II test. Adding [the third row](research/TwoShift.md) lowers the first successful index at 2,240 inputs and lowers the sample maximum from 27 to 15. Factoring costs are excluded from this index comparison.
* At [102298249](research/reviews/Endpoints.md) all three Type II searches miss through index five. The coefficients 23, 37, 43 all fail and the fourth squarefree nonresidue 46 succeeds. Type II succeeds at six. At [944329](research/reviews/Focus.md) all the density and growth inequalities hold despite 64 successful offsets. These are computational tests, with separate reproductions.
* [The latest source checks](research/ClaimsUpdate.md) found no correction to the assumption in the Auro Zera file. Its [fixed search](research/reviews/Claims.md) fails at $165199609=12853^2$. [Examples](ESC/Examples.lean) verifies a strict solution there. [The G7 review](research/reviews/UnitSquare.md) distinguishes the unit squares from the other 2,723 excluded residues.
* [Barriers](ESC/Barriers.lean) constructs arbitrarily large solvable primes whose squares miss any given initial segment of offsets. Both inputs defeat the fixed search rectangle. This does not prove unbounded first offsets for prime inputs.

## Verification record

Lean 4.36.0 and pinned Mathlib. [The check script](scripts/check.sh) built the library, ran [Audit.lean](Audit.lean) over **1,768 theorem declarations across 67 local modules** including private and generated ones, and rechecked the numerical examples. Only `propext`, `Quot.sound` and `Classical.choice` were allowed. No GRH assumption was used.

With `--replay`, Lean's kernel and Nanoda accepted the exported central results and their transitive dependencies. Nanoda reported **74,873 declarations** with no errors. This count includes library dependencies. The export list is explicit in the script. An earlier parallel whole-directory replay crashed and another checker could not read this toolchain's headers. The successful runs used `leanchecker --from-export` and `nanoda_bin`. Replaying an equivalence checks the reduction, leaving its open proposition to be proved.

Each of the six parallel lines of work received a separate [agent review](research/reviews). These are internal reviews. External projects are attributed individually, with inspection and local builds distinguished.

## Resume

Fetch the latest `main` and preserve local work. Compare new primary sources with the last scan before choosing tasks. For each proposed improvement identify the precise remaining implication and test its boundary cases. Keep separate reviews, run `scripts/check.sh` and use `scripts/check.sh --replay` after central changes. Update this state and the queue before pushing reviewed work.
