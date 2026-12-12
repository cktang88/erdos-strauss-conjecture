# Erdős–Straus in Lean 4

**Open.** For every integer $n\ge2$, are there positive integers $x,y,z$ with

$$\frac4n=\frac1x+\frac1y+\frac1z\;?$$

This project proves reductions in both directions and checks proposed shortcuts. The universal existence step remains open. The Lean proofs use no GRH hypothesis.

[Current state](STATE.md) · [Ranked work queue](WORKQUEUE.md) · [Literature and revision checks](research/Literature.md) · [Independent agent reviews](research/reviews)

## The remaining question

For a prime $p=4M+1$ that passes the [four offset exclusions](research/Fifteen.md), fails both [complete Type II tests](research/Remaining.md) and satisfies the [divisor-count restrictions](research/Pointwise.md), must there exist positive $u,a,s$ with

$$
\gcd(u,a)=1,\quad 22ua<p,\quad ua\nmid M,\quad 19\le s<p,
\quad s\mid ap+u,\quad 4ua\mid s+p\;?
$$

[`ESC.conjecture_iff_pointwise`](ESC/PairBound.lean) proves this is equivalent to Erdős–Straus. On [unit squares modulo 892371480](ESC/UnitSquare.lean) the coefficient 22 can be replaced by 58. A hit yields an explicit triple by taking $d=(s+p)/(4ua)$ and $v=(ap+u)/s$, then $(x,y,z)=(dau,duv,pdav)$.

## Current attack

[Division with remainder](research/Remainder.md) gives two sufficient conditions starting from $M$. In a finite test they covered all 42 misses of a search based on exact divisors of $M$ among the 11,250 primes below $10^8$ surviving the first four offsets. The remaining difficulty is to force a suitable divisor at an arbitrary prime. [The first eligible product](research/FirstPair.md) can fail even when the initial congruences look identical.

## Proof map

| Step | Checked statement |
|---|---|
| [Rational target](ESC/Statement.lean) and [distinctness](ESC/Equivalence.lean) | Reduction to primes and equivalence with [Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), which requires distinct denominators for $n>2$. |
| [Completion](research/Completion.md) and [attack tree](ESC/AttackTree.lean) | A terminating decision procedure per prime. A residual prime returning `false` would disprove the conjecture. |
| [Type II](research/TwoShift.md) and [Type I](research/Windows.md) | Exact divisor tests with adjustable limits. The index bounds exclude the cost of factoring. |
| [Linear exchange](research/Linear.md) and [short pair](research/Pointwise.md) | A proof of the remaining implication would complete the conjecture. |
| [Claim audit](research/reviews/Claims.md) | The linked Auro Zera Lean result uses an extra axiom. The script fails at $165199609$, where Lean verifies a valid triple. |

## Reproduce

Use the pinned Lean 4.36.0 toolchain, Mathlib revision in `lake-manifest.json` and Python 3.10 or later. The scripts below use Python's standard library.

```sh
lake exe cache get
scripts/check.sh
scripts/check.sh --replay
python3 scripts/probe.py
python3 scripts/rank_probe.py 166184929 102298249
python3 scripts/rotation.py
python3 scripts/split_probe.py
python3 scripts/factor_pairs.py 100000000
python3 scripts/remainder_probe.py 100000000
```

[`Audit.lean`](Audit.lean) independently checks the rational statements and rejects local axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The optional replay exports selected key theorems with their dependencies and checks them using Lean's kernel and Nanoda. The numerical probes are experiments. See [the verification record](STATE.md) for scope.
