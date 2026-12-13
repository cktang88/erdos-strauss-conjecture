# Choose the sign before searching for a divisor

[Full equivalence in Lean](../ESC/ReservePrime.lean) · [Two factors in Lean](../ESC/ReserveCover.lean) · [Reproduction script](../scripts/reserve_cover.py) · [Equivalence review](reviews/ReservePrime.md) · [Two-factor review](reviews/ReserveCover.md) · [Modulus 56 review](reviews/Reserve56.md)

**Decision.** Stop trying to supply the offset from a fixed list of root factors. The [test at 8803369](SeedSupply.md) rules out even unrestricted multiplication of those factors before imposing complete Type II failure. Keep the offset free and try to reserve a prime from a linear form instead. This gives an exact open target and a new sufficient construction. We still need to prove that the required factors occur for each remaining prime.

## An exact target without the trial cutoff

Let $p$ be a prime satisfying [ThirdResidual](../ESC/Mordell.lean) at which [QuickII](Remaining.md) fails. Write $\chi(x)=(x/p)$. The theorem **ReservePrime.sol_iff** states that $p$ has a solution if and only if there are $0<u<p$ and $k>0$ with
$$
(u,k)=1,\quad \chi(k)=1,\quad M=4uk,\quad F=kp+u,
\qquad M\nmid p-1,\quad M\nmid p(k-1)+u,
$$
and a prime $r$ and positive integer $t$ satisfying
$$
\chi(r)=-1,\qquad tr\mid F,\qquad t\equiv-p\bmod M .
$$
The theorem **ReservePrime.conjecture_iff** puts this target at the end of the full reduction including the fourth offset and sparsity tests. There is no restriction on the sign of $u$. The prime $r$ can divide $t$ only if the product fits. For a correctly chosen $r$, one may work on the smaller cofactor $F/r$.

Start with the [short pair](../ESC/PairBound.lean), $sb=ap+u$ and $s+p=4uad$. Since $s\mid4a^2d+1$, the sign of $d$ is negative. Reducing $(p+s)b$ modulo $p$ and cancelling $\chi(u)$ gives $\chi(a)\chi(b)=-1$. If $a$ is negative, exchange $a,b$. The new offset $t$ satisfies $ta=bp+u$, $t+p=4ubd$. Either way, keep the positive coordinate as $k$ and take any negative prime of the other coordinate. This is the reserved factor. For the two displayed exclusions apply the [linear Type II test](../ESC/Linear.lean) to the divisor and its complement. The reverse implication only needs the two divisibilities with $r$ dropped.

The exchange can make both $k$ and $t$ larger than $p$. At $8803369$ the successful short data $(u,a,s,b)=(1,488,151,28450623)$ become $k=28450623$, $t=513240435551$. The offset 151 is the first in the [small trial family](SeedSmall.md). QuickII already succeeds at offset 107. The following [two controls](../scripts/reserve_cover.py) show why fixing the smaller or larger negative prime in advance can lose an otherwise successful pair. Each $F$ has just one divisor in the required class and none in class $-1$.

| $p$ | $k,u$ | Negative prime factors of $F$ | Only possible reserve | $t$ |
|---:|---:|---|---:|---:|
| 8803369 | 28450623, 1 | 61, 13871363123 | 61 | 513240435551 |
| 418849 | 7, 3 | 59, 24847 | 24847 | 59 |

## Force one of eight residues

[ReserveCover.force](../ESC/ReserveCover.lean) is an unconditional finite implication. Here is its character application on paper. Every odd divisor $d\mid F$ is a unit modulo $M$ and
$$
\chi(d)=(p/d)=(-uk/d)
$$
since $pk^2\equiv-uk\bmod d$. The character $\psi(d)=(-uk/d)$ has conductor dividing $M$ and $\psi(-1)=-1$. If $\chi(u)=1$, any desired $t$ and its complement in $F$ both have negative character. Take two negative primes $\ell,r$ with $\ell r\mid F$, allowing equality with sufficient multiplicity. Let $A$ be the odd part of $F/(\ell r)$.

Use $H=\ker\psi$ in the units modulo $M$. Take $D$ to be any set of distinct residues of positive-character divisors of $A$. In $H$ form
$$
B=\{-z/f,\ -Af/z:f\in\{\ell,r\},\ z\in\{1,p\}\}.
$$
If $|D|+|B|>|H|$, there is a solution. Indeed if $d\mid A$ realizes a common residue, then $fd$ or $f(A/d)$ divides $F$ and is congruent to $-z$. The second case uses cancellation of $d$ modulo $M$. Either linear branch suffices. The Lean theorem also works for any verified finite ambient set and supplied residues. The [review](reviews/ReserveCover.md) gives the exact extension to the other coset for a fixed allocation.

At $9601$, take $k=14,u=1$, $F=29\cdot103\cdot45$, $A=45$. The verified sets have sizes $6,8,12$. Removing all the complementary tests or fixing one prime leaves only four test residues. Even removing one entire pair $(z,f)$ makes the strict count fail. Any seven of the eight suffice. The actual Type I divisors are 87 and 927. This example has a separate fixed Type II hit at offset 19.

## When one negative prime already forces a hit

The following is a paper deduction with [independent residue checks](reviews/Reserve56.md). For a Mordell prime $p\equiv9,25\bmod56$ consider either $F=14p+1$ or $F=p+14$, so $M=56$. Say a prime factor is negative when $(-14/r)=-1$. A hit means a divisor of this $F$ in either class $-1,-p\bmod56$.

**If $27\mid F$, a hit exists exactly when $F$ has a negative prime factor.** For example, $p=775681$ gives $14p+1=27\cdot5\cdot257\cdot313$. The prime 257 is negative. A hit is $34695=27\cdot5\cdot257\equiv-p\bmod56$.

For the proof take $F=LZ$, where $L=27$ or $15$ divides $F$. All divisors of $L$ have positive character. Write each divisor as $dx$ with $d\mid L$, $x\mid Z$. Including its complement gives four target classes $-1,-p,-F,-F/p$. For each negative class of $x$ test its products with the four divisors of $L$. At 27 no class avoids the targets. At 15 the following are the only survivors.

| $p\bmod56$ | $14p+1$ | $p+14$ |
|---|---|---|
| 9 | 29 | 17, 31 |
| 25 | 43 | 33, 47 |

In particular when $p\equiv1\bmod5$, both forms are divisible by 15. Each misses exactly if all prime factors are positive or its exceptional pattern below holds.

* For $14p+1$, all primes of $Z$ are 1 or the indicated singleton modulo 56.
* For $p+14$, exactly two prime factors of $Z$, with multiplicity, lie in the indicated pair and every other prime is 1 or 15 modulo 56.

To see this, multiply one negative prime by any positive prime of $Z$. The allowed ratios are 1 for a singleton and 1 or 15 for a pair. Each singleton squares to 1. In a pair, every triple product is 41 or 55, so the total number of negative primes is exactly two if nonzero, by positivity of $Z$. Multiplication by 15 interchanges the two classes. This proves sufficiency as well. Both exceptional patterns can coexist, for example at $14544721$. If $p\equiv-1\bmod13$ as well as $1\bmod5$, the factor 13 divides both quotients and rules out both exceptional patterns.

This last calculation gives a factorization obstruction at two forms. The [controls](reviews/Reserve56.md) show why the next step must use relations with other forms or full Type II failure. No fixed finite list of forms is asserted to suffice.
