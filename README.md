# Erdős–Straus in Lean 4

**Open.** For every integer $n\ge2$, are there positive integers $x,y,z$ with

$$\frac4n=\frac1x+\frac1y+\frac1z\;?$$

This project proves reductions in both directions and checks proposed shortcuts. The universal existence step remains open. The Lean proofs use no GRH hypothesis.

[Current state](STATE.md) · [Long-term program](PROGRAM.md) · [Ranked work queue](WORKQUEUE.md) · [Publication candidates](#publication-candidates-december-2026) · [OpenAI through December 12](research/OpenAIReview.md) · [Beal and family 385](programs/C.md#december-15-2026--c3-testing-family-385) · [Prior work on the sign results (Bright–Loughran, Yamamoto)](research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction) · [Family 387 screen](research/Literature.md#december-27--family-387-leading-coefficients-artin-holomorphy-and-synthetic-cohomology) · [Literature and revision checks](research/Literature.md) · [Independent agent reviews](research/reviews)

**January 1 UTC · [What the Fourier tests settle](programs/C.md#what-the-fourier-tests-settle).** All three benchmark primes already have Type II solutions. At the offset with four sign samples the norm has only 32 divisors, including a prime factor that gives the answer directly. The certificates and multiplicity results leave [the decisive case](research/Remaining.md) open. If both Type II tests fail at **every** allowed index for one prime, what forces a Type I solution?

**January 1 UTC · [Single-target Fourier tests](programs/C.md#january-1-2027-utc--c3-positivity-of-an-odd-packet).** A Gram determinant propagates signs and certifies all three hard primes at selected offsets. For almost all primes in each fixed Mordell progression, [the arithmetic argument](programs/C.md#january-1-2027-utc--c3-sparse-signed-certificates-at-many-gcds) supplies many different gcds near $(\log p)^2$ where the usual first denominator and the dual test both miss. A [short ordered list](programs/C.md#combining-the-odd-packet-and-the-arithmetic-count) can also certify hits with far fewer signed terms than the individual absolute-tail inequality requires. These are unconditional paper results. [Lean](ESC/NormSigns.lean) checks selected finite implications. The exceptional inputs remain open.

**December 31 · Two sufficient conditions.** A [signed cycle](programs/C.md#december-31-2026--c1-exact-positivity-from-sign-changes-on-an-orbit) forces exact hits on selected rows, including examples at all three hard primes. A [norm inequality](programs/C.md#december-31-2026--c3-moving-type-i-norm) gives an infinite family for every fixed $K$ where the first $K$ nonresidue offsets miss, yet the corresponding norms yield $K$ distinct Type I solutions. The [Lean proof](ESC/OddCycle.lean) covers the signed orbit implication. The [reviewed infinite-family arguments](research/reviews/Dec31Positive.md) are on paper. The general implication from complete Type II failure remains open.

**December 31.** The [new row test](programs/B.md#december-31-2026--b4-bounded-character-orders-in-a-quickii-row) shows that a divisor can agree with the target under every character through order $p^{1/15}$ even when both exact searches at that index fail. This holds in many rows for almost all primes $p\equiv1\bmod4$, and for every sufficiently large such prime assuming Dedekind GRH. The argument is on paper. See the [source review](research/Literature.md#december-31--gln-and-families-388391).

## What a counterexample would imply

[Lean now proves](ESC/PairedNorm.lean) that a counterexample would give a prime $p=4M+1$ with a positive split
$$
M=i+j,\qquad c^2=p+12ij.
$$
A [pair of norms](research/PairedNorm.md) forces the square. It also limits how the split can be used. Every prime factor of $12ij(i+j)$ is a quadratic residue modulo $p$. A Type I solution needs a common factor divisible by a nonresidue.

[PrimeSeed.supply](ESC/PrimeSeed.lean) finds nonresidue primes from $p$ and a prescribed determinant. [ScaledFrame.start](ESC/ScaledFrame.lean) builds integral rows from these primes. The open question is how to choose a row with the required divisor. See the [ranked work queue](WORKQUEUE.md) and [controls for failed selection rules](research/PairedNorm.md).

## Why allow different signs?

The [mixed construction](research/MixedFrame.md) uses $(2ab)^2\equiv1\bmod s$. An earlier geometric construction required a single sign for the inverse. At $s=375$ the value $2ab=124$ is $+1$ modulo 3 and $-1$ modulo 125. This gives
$$
\frac4{225289}=\frac1{56416}+\frac1{33906016}+\frac1{88821539984}.
$$
[Lean](ESC/MixedFrame.lean) proves the construction and an infinite family in which the two signs save an arbitrarily large amount in the auxiliary squared length for fixed data. The [finite comparison](scripts/mixed_frame.py) across all triples at $225289$ is outside Lean. The [open step](WORKQUEUE.md) is choosing compatible data from an arbitrary input prime.

## Can four equal terms always be compressed to three?

[Lean proves](ESC/Refinement.lean) that every equality between two finite lists of positive unit fractions can be realized using only the following reversible split, in any order and with repetitions allowed.
$$
\frac1{ak}\ \longleftrightarrow\ \frac1{(a+1)k}+\frac1{a(a+1)k}.
$$
The challenge is to shorten four copies of $1/n$ without knowing the final list in advance.

One [constructive identity](research/Thirds.md) starts with three copies, changes the ratio of two summands and lets a pair merge. [RatioTransfer.family](ESC/RatioTransfer.lean) constructs both endpoints in a family that includes $322030801$, where a previous search with four terms gets trapped. It remains open how to choose a successful transformation for an arbitrary prime. The [six investigations](research/reviews/Natural.md) include two further geometric approaches and the controls that changed the ranking.

## The remaining question

For a prime $p=4M+1$ that passes the [four offset exclusions](research/Fifteen.md), fails both [complete Type II tests](research/Remaining.md) and satisfies the [divisor-count restrictions](research/Pointwise.md), must there exist positive $u,a,s$ with

$$
\gcd(u,a)=1,\quad 22ua<p,\quad ua\nmid M,\quad 19\le s<p,
\quad s\mid ap+u,\quad 4ua\mid s+p\;?
$$

[`ESC.conjecture_iff_pointwise`](ESC/PairBound.lean) proves this is equivalent to Erdős–Straus. On [unit squares modulo 892371480](ESC/UnitSquare.lean) the coefficient 22 can be replaced by 58. A hit yields an explicit triple by taking $d=(s+p)/(4ua)$ and $v=(ap+u)/s$, then $(x,y,z)=(dau,duv,pdav)$.

**Why this step resists the reductions.** At the hardest primes examined, Type II is delayed mainly at indices where $M+i$ is built only from quadratic residues modulo $p$. A paper lemma shows that reciprocity then excludes the second test there. The inputs guaranteed here have so far decided only those signs. A proof must place a divisor in one exact residue class for the given $p$. See [what delays Type II](research/HardPrimes.md).

## Current attack

Use [both Type II failures across all allowed indices](research/Remaining.md) for one fixed prime. The [work queue](WORKQUEUE.md) asks for a constraint linking indices that forces a Type I hit or eliminates a specified class of residual inputs. The [Fourier assessment](programs/C.md#what-the-fourier-tests-settle) explains why the earlier certificate comparisons leave this implication open.

## Earlier exact formulations

The following reductions are reference material. The [archive](archive/2027-01-01/README.md) preserves the old plans and their outcomes.

At each Mordell prime where both Type II tests fail, write $p=F_a a+r_a$ with $0\le r_a<a$ for each positive index $a$. [Lean proves](ESC/RemainderPair.lean) that the remaining task is exactly to find $a,b$ with
$$
c=ab-r_a b-r_b a>0,\qquad 4c\mid F_a+F_b+1.
$$
Putting $d=(F_a+F_b+1)/(4c)$ gives the three denominators $dca,dcb,pdab$. See the [proof and failed shortcut](research/RemainderPair.md). The [larger-numerator criterion](research/Numerator.md) gives another way to close this gap by finding a prime nonresidue $q$ for which $4q/p$ is a sum of three positive unit fractions.

### Choosing the offset

[Lean proves](ESC/LongRemainder.lean) that one can instead seek a single integer $t>p$, $t\equiv3\bmod4$. Put $K=(p+t)/4$. The entire test at that offset is
$$
t-(pK\bmod t)\ \mid\ K^2.
$$
The open step is to choose an offset that passes. The [derivation](research/LongRemainder.md) uses both denominators of a solution to prove necessity. [Vieta descent](research/Neighbor.md) rules out two adjacent integral ratios at the same denominator sum, even if the congruence on the ratios is dropped.

There is also a [sufficient test](research/TwoReturns.md) for offsets of either size. At $p=69001,t=87$ the divisor residues form a set of size 16. Multiplication by $p$ sends 7 elements back into the set and multiplication by $-p^2$ sends 10 back. One input must pass both tests. The [checked example](ESC/TwoReturns.lean) completes this row. No argument yet forces enough such returns at every remaining prime.

### A product and a quotient with the same target

[NegativeOffset.conjecture_iff](ESC/NegativeOffset.lean) reduces the remaining implication to finding $p+t=4K$, $(t/p)=-1$ and two divisors $x,y$ of $K$ with $(x/p)=(y/p)=1$ and $t\mid x+py$. The offset can exceed $p$. In [the same set of residues](research/NegativeOffset.md) the Type II exclusion rules out a product equal to $-p$, while the goal asks for a quotient equal to $-p$. A comparison at two primes explains why a tensor that forgets the output labels cannot decide this.

The [moving-offset theorem](research/MovingOffset.md) explains why allowing two copies of each prime factor can change a miss to full coverage for almost all primes in a specified family. [Lean checks](ESC/Ternary.lean) the finite count and completion. The analytic transfer is on paper. This theorem leaves the pointwise gap open.

### Forcing a divisor by choosing a prime factor

[ReservePrime.conjecture_iff](ESC/ReservePrime.lean) gives an exact alternative. For the remaining primes, choose coprime $0<u<p$, $k>0$ with $(k/p)=1$ and find a prime nonresidue $r$ and a divisor $t$ satisfying $tr\mid kp+u$ and $4uk\mid t+p$, subject to the [two exclusions](research/ReservePrime.md). The offset $t$ may be larger than $p$. Uniform existence is open.

One [checked case](ESC/Reserve56.lean) takes $p\equiv9,25\bmod56$ and $F=14p+1$ or $p+14$. If $27\mid F$, a divisor in either class $-1,-p\bmod56$ exists exactly when a prime factor of $F$ belongs to [twelve explicit classes](research/ReservePrime.md#when-one-negative-prime-already-forces-a-hit). Such a factor gives a solution.

### Fixed norm and changing prime

For $p+s=4qW$ with $0<s<p$, [NormReroute](ESC/NormReroute.lean) lets the prime factor change while preserving $s$ and $D=qv$. One needs $s\mid p^2+4qv$ and $v\mid qW^2$. When $p\equiv1\bmod24$, $q$ has negative character and $v=2$ or $3$, the first test already forces the second. See [the twelve December 12 manuscripts and their uses](research/December12Components.md) for this proof, the several-row criterion, the ternary lift and the [remaining work](WORKQUEUE.md).

### Joint signs and tensor geometry

[The arithmetic proof](ESC/SharedLabel.lean) forces a solution whenever the same Jacobi signs cannot consistently label the two divisor rows. It gives cycle, determinant and three-index tests. The [paper application](research/SharedLabel.md) uses OpenAI's December modular tensor theorem and an [interpolation improvement](research/reviews/SharedLabel.md). The outstanding step is to construct the data at each remaining prime. [The path test](research/TensorHeight.md) and [the offset 31 test](research/InverseCenter.md) are independent Lean results.

### Earlier transfer approach

[One marked solution at a smaller nonsquare](research/Origins.md) can feed either of the two branches. The [exchange](research/Exchange.md) and [Lean equivalence](ESC/Exchange.lean) retain the order of the factors through the transfer. At $2521$ one choice of certificate forces an intermediate input above $2521$ and another goes below it. We need a rule guaranteeing a compatible choice at every remaining prime. The [product construction](research/LocalProduct.md) on paper explains a limitation of methods based solely on compatible local residues. It produces no ordinary counterexample.

## Other exact approaches

[Ordering two linked offsets](research/Leaves.md) gives a [Lean equivalence](ESC/Leaves.lean) with one open implication. For a prime that survives the initial filters and has neither a Type II nor a unit-family solution, look for $t\mid4da^2+1$ with $t^2\le4da^2$ and the stated character and size restrictions. If the first row $4da\mid p+t$ with $t\ge19$ always misses, the remaining task is to force $4da\mid pt+1$ for some admissible triple. The shorter offset satisfies $dt^2<p^2$.

For the reciprocal row set $K=(pt+1)/4$. [Lean splits the open implication into classes 1 and 4 modulo 5](ESC/Frontier.lean). Remove [successes below 19](research/SmallRoot.md). The [remaining task](research/Encounter.md) is to force a divisor $D\mid K^2$ with $t^2<4D$, $D<K$ and $t\mid4D+1$ at some $t\equiv3\pmod4$, $19\le t$, $11t^2<p^2$, with $44(t+8)z^2<tp^2$ for every prime $z\mid K$.

The [norm divisor criterion](research/NormDivisor.md) avoids ordering the divisors. Under the same exclusions before removing small reciprocal offsets, it suffices and is necessary to find $d\ge11$ with Jacobi symbol $(d/p)=-1$ and $u>0$, $4du<p$, such that a divisor of $p^2+4du^2$ is $-p\bmod4du$. Both complementary divisors then work. [Lean](ESC/NormGrowth.lean) gives a sufficient criterion from independent divisor choices. The [parity criterion](research/AllParity.md) detects a match by counting distinct classes after a gcd filter, including for composite $d,u$.

[Lean](ESC/ElevenBranch.lean) now classifies all [misses at $d=11,u=1$](research/SafePrime.md) under Core and negative symbol at 11. A prime factor [such as 89](research/ElevenRescue.md) can force Type II even when it contributes the identity modulo 44. The [two-root bound](research/RootLimit.md) explains why extending that construction needs new cofactors.

The [OpenAI review](research/OpenAIReview.md) covers all 18 math manuscripts released November 29 through December 12, 2026. The [inverse count](research/Dedekind.md) supplies many candidates for every sufficiently large Mordell prime, but at most a vanishing fraction can satisfy the sum. [Quantitative spacing](research/Periods.md) and [exclusive primes](research/Heights.md) illustrate how the external hypotheses enter. The [tensor comparison](research/ArithmeticTensor.md) shows why joint residue labels matter.

The [inverse test](research/Inverse.md) gives a second exact formulation. At each prime in the six Mordell classes, the goal is to prove either Type II success or the existence of some $0<2g<p$ for which the least positive residues $r=-p\bmod4g$ and $t=r^{-1}\bmod4g$ give $c=(rt-1)/(4g)$ satisfying

* $c\mid g$, or
* $a\mid g$ with $11a\le g$ and $a=c+kr$ or $a=c+kt$ for some $k\ge1$.

[Lean proves the equivalence](ESC/InverseMordell.lean). The [unit quotient](research/One.md) recovers a classical sufficient family. We still need to show that the two complete tests cannot fail together. [Four solvable primes](research/Blind.md) invalidate the earlier restricted search by exact divisors and two remainders.

## Publication candidates (December 2026)

This historical list is parked. None of these results settles Erdős–Straus. They are ranked by how likely each is to stand as a short paper or note. **Novelty is not established for any of them.** Each needs a literature search and an outside referee before submission.

1. **Unit-fraction rewrite completeness.** Any two finite lists of positive unit fractions with the same sum are connected by the single reversible move $1/(an)\leftrightarrow1/((a+1)n)+1/(a(a+1)n)$. Erdős–Straus is equivalent to reaching three terms from four copies of $1/n$. *Status:* connectivity checked in Lean ([Refinement.complete](ESC/Refinement.lean)), bounds on intermediate length on paper ([notes](research/Refinement.md)). *Still needed:* check whether connectivity is folklore, and formalize the length bound.
2. **A checked library of exact reductions.** 174 Lean modules with about 1,220 stated theorems and lemmas, including 36 equivalences with the conjecture, [equivalence with the formal Erdős Problem 242](ESC/Equivalence.lean) and a [terminating decision procedure for each prime](ESC/AttackTree.lean). *Status:* Lean, with axioms restricted by [Audit.lean](Audit.lean). *Still needed:* consolidation and documentation. Most statements are reformulations, so this is a formalization report rather than new number theory.
3. **Limits of construction methods.** Fixed rational rules from a quadratic representation succeed on only $O(X^{1/2+\varepsilon})$ primes in unit-square classes ([QuadraticMenus](research/QuadraticMenus.md), paper). For every $m\ge2$ there are arbitrarily large primes $p\equiv1\bmod m$ where mixed signs reach length one while every conventional sign needs length at least $(4m+1)^2+1$ ([MixedFrame.separation](ESC/MixedFrame.lean), Lean). Adjacent fixed-sum pairs cannot both divide ([Neighbor.separate](ESC/Neighbor.lean), Lean). A reciprocity lemma explains most delayed indices at the hardest observed primes ([HardPrimes](research/HardPrimes.md), paper and computation). *Still needed:* a unifying theorem. Mordell's classical obstruction and Elsholtz–Tao already cover the general idea, so without one this is a survey.
4. **One versus two copies of a prime factor.** At a prescribed moving offset, divisors of $K$ typically miss both targets while divisors of $\operatorname{rad}(K)^2$ reach every residue, with $o(X/(\log X)^{3/2})$ exceptions in a split family ([MovingOffset](research/MovingOffset.md)). *Status:* finite count in Lean ([Ternary](ESC/Ternary.lean)), sieve on paper. *Still needed:* its exceptional-set bound is weaker than those in the [literature](research/Literature.md), so the interest is the mechanism alone.

**Not candidates.** Finite verifications (the literature reaches $10^{18}$), single-prime certificates and the claim audits. The audits are better filed as issues on the projects they concern.

## Proof map

| Step | Checked statement |
|---|---|
| [Rational target](ESC/Statement.lean) and [distinctness](ESC/Equivalence.lean) | Reduction to primes and equivalence with [Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), which requires distinct denominators for $n>2$. |
| [Completion](research/Completion.md) and [attack tree](ESC/AttackTree.lean) | A terminating decision procedure per prime. A residual prime returning `false` would disprove the conjecture. |
| [Type II](research/TwoShift.md) and [Type I](research/Windows.md) | Exact divisor tests with adjustable limits. The index bounds exclude the cost of factoring. |
| [Linear exchange](research/Linear.md) and [short pair](research/Pointwise.md) | A proof of the remaining implication would complete the conjecture. |
| [Remainder pair](research/RemainderPair.md) and [numerator](research/Numerator.md) | Two constructive equivalents after Type II exclusion. |
| [Claim audit](research/reviews/Claims.md) | The linked Auro Zera Lean result uses an extra axiom. The script fails at $165199609$, where Lean verifies a valid triple. |

## Reproduce

Use the pinned Lean 4.36.0 toolchain, Mathlib revision in `lake-manifest.json` and Python 3.10 or later. The check script needs SymPy and NumPy. The separate safe-prime survey in [SafePrime](research/SafePrime.md) also needs SymPy.

```sh
lake exe cache get
scripts/check.sh
scripts/check.sh --replay
python3 scripts/decide_prime.py --check 1201 729242089
python3 scripts/inverse_probe.py --check --table --bound 100000000
python3 scripts/probe.py
python3 scripts/least_supplier.py
python3 scripts/large_g.py
python3 scripts/rank_probe.py 166184929 102298249
python3 scripts/rotation.py
python3 scripts/split_probe.py
python3 scripts/factor_pairs.py 100000000
python3 scripts/remainder_probe.py 100000000
```

[`Audit.lean`](Audit.lean) independently checks the rational statements and rejects local axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The optional replay exports selected key theorems with their dependencies and checks them using Lean's kernel and Nanoda. The [Python prime search](research/reviews/Decide.md) and numerical probes are outside Lean. See [the verification record](STATE.md) for scope.
