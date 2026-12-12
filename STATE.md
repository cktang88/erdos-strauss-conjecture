# Project state

December 11, 2026, Chicago. **Open.** The default branch is [main](https://github.com/cktang88/erdos-strauss-conjecture). Start with the [ranked queue](WORKQUEUE.md), [Lean reduction](ESC/Squarefree.lean) and [literature](research/Literature.md).

## Current primary target

[Remaining](research/Remaining.md) derives the implication `ESC.Missing`. For a residual prime where both short Type II tests fail, find a squarefree quadratic nonresidue $d$ and positive $a,s$ with $2ad<p$, $15\le s<p$, $s\mid4a^2d+1$ and $4ad\mid s+p$. This statement is equivalent to the full conjecture. Prescribing the least nonresidue can lose every Type I witness at 2689, but that prime has a Type II witness.

[The finite probe](research/Remaining.md) finds 2,681 residual primes below $10^7$. All pass Type II, so none supplies the hypothesis of the open implication. The first successful index reaches 27. Even 14 failures in both rows do not suffice to prescribe the least nonresidue, as witnessed by $7257721$.

At [166184929](research/Rank.md) the first **two** ranks fail, even after 22 indices miss in both original Type II rows. The third rank gives $(d,a,s)=(59,2,135)$. The numerical claim is independently reproduced. Lean checks the fixed-coefficient bounds. At residual primes without Type II, [Fifteen](research/Fifteen.md) excludes the shift 15 and [Linear](research/Linear.md) requires a coprime pair with disjoint divisor residues.

## A bounded reformulation

[Statement](ESC/Statement.lean) defines the rational conjecture. [Equivalence](ESC/Equivalence.lean) proves its equivalence to the strict version for $n>2$. [Mordell](ESC/Mordell.lean) gives a necessary and sufficient test for failure of every positive offset $4x-p\le12$. Call this predicate `ThirdResidual p`.

For every prime $p$ satisfying that predicate, prove there are natural numbers $x,q,c$ such that

$$
p+15\le4x,\quad 2x<p,\quad q\mid x,\quad q\text{ an odd prime},\quad
\left(\frac qp\right)=-1,\quad c\mid x^2,
$$

$$
4x-p\mid c+x\qquad\text{or}\qquad4x-p\mid 4c+1.
$$

This is `ESC.Coverage`. [AttackTree](ESC/AttackTree.lean) proves **both directions** of equivalence with the conjecture. Both divisor alternatives enter the equivalence. The equivalent linear-divisor and square-divisor targets are `SieveCoverage` and `DualCoverage`. All three targets are open propositions. For disproof it is necessary and sufficient to give a residual prime where `primeSearch p = false`.

## What has been checked

* [Eleven](ESC/Eleven.lean) gives an exact factorization when offset 11 fails outside the square classes. [Three checked primes](ESC/ElevenExamples.lean) exclude automatic transfer to 15 or 19.
* [Completion](ESC/Completion.lean) gives a complete terminating procedure at one prime with at most $3k(\lfloor\log_2 k\rfloor+2)$ candidate slots for $p=4k+1$. Independent enumeration covered all 1,503 relevant prescribed denominators below 200.
* [TypeII](ESC/TypeII.lean) proves a bounded two-branch sieve. [Character](ESC/Character.lean) constrains the prime factors of each completable denominator. [CrossShift](ESC/CrossShift.lean) rules out a proposed exchange of indices at 2521.
* [Transfer](ESC/Transfer.lean) combines two different index choices. For a residual prime $p=4M+1$, testing both Type II rows up to $3i^2\le M$ is exact. The Type I search in this criterion still has $M$ indices.
* [Windows](research/Windows.md) replaces that Type I sweep with four adjustable searches. If $5p^3\le8SEB^2C$, the combined criterion is exact. Equal limits take $O(p^{3/5})$ outer indices plus divisor enumeration.
* [Barriers](ESC/Barriers.lean) constructs arbitrarily large solvable primes whose squares miss every offset up to an arbitrary fixed bound, while both inputs defeat a specified fixed search rectangle. It also escapes two sieve cutoffs. This gives no bound on the first successful offset for prime inputs.
* The [source audit](research/reviews/Claims.md) confirms the upstream assumption and an actual solver failure at $165199609=12853^2$. [Examples](ESC/Examples.lean) checks an explicit strict solution.
* All six initial workstreams have separate [internal reviews](research/reviews). These are adversarial checks by other agents. No external peer review is claimed.

## Resuming

Fetch the newest main and preserve local work. Compare the queue with new primary sources and commits. Take a concrete test of a missing implication. Keep the intended target visible, record counterexamples and review each proposed argument independently. Run `scripts/check.sh` before pushing. Run `scripts/check.sh --replay` after changing the central reduction. Update this file and the queue with the checked scope.
