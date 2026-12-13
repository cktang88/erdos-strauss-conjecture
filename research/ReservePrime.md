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

[Reserve56.hit_iff and force](../ESC/Reserve56.lean) prove the rule at 27 for any natural number in the two classes. The [Lean review](reviews/Reserve56Lean.md) checks the prime extraction and all 48 cases independently. The character interpretation and the classification at 15 are on paper with [independent residue checks](reviews/Reserve56.md).

For $p\equiv9,25\bmod56$ consider either $F=14p+1$ or $F=p+14$, so $M=56$. Say a prime factor is negative when $(-14/r)=-1$. A hit means a divisor of this $F$ in either class $-1,-p\bmod56$.

**If $27\mid F$, a hit exists exactly when $F$ has a negative prime factor.** For example, $p=775681$ gives $14p+1=27\cdot5\cdot257\cdot313$. The prime 257 is negative. A hit is $34695=27\cdot5\cdot257\equiv-p\bmod56$.

Lean uses the explicit classes $11,17,29,31,33,37,41,43,47,51,53,55$. Necessity follows by induction on products since any product in this list has a factor in the list. For sufficiency, a listed prime differs from 3 and can be multiplied by any divisor of 27. Either this product or its complement hits for at least one choice. The factor 9 would be insufficient at $p=22129$ where $14p+1=9\cdot29\cdot1187$.

For the residue calculation take $F=LZ$, where $L=27$ or $15$ divides $F$. All divisors of $L$ have positive character. Write each divisor as $dx$ with $d\mid L$, $x\mid Z$. Including its complement gives four target classes $-1,-p,-F,-F/p$. For each negative class of $x$ test its products with the four divisors of $L$. At 27 no class avoids the targets. At 15 the following are the only survivors.

| $p\bmod56$ | $14p+1$ | $p+14$ |
|---|---|---|
| 9 | 29 | 17, 31 |
| 25 | 43 | 33, 47 |

In particular when $p\equiv1\bmod5$, both forms are divisible by 15. Each misses exactly if all prime factors are positive or its exceptional pattern below holds.

* For $14p+1$, all primes of $Z$ are 1 or the indicated singleton modulo 56.
* For $p+14$, exactly two prime factors of $Z$, with multiplicity, lie in the indicated pair and every other prime is 1 or 15 modulo 56.

To see this, multiply one negative prime by any positive prime of $Z$. The allowed ratios are 1 for a singleton and 1 or 15 for a pair. Each singleton squares to 1. In a pair, every triple product is 41 or 55, so the total number of negative primes is exactly two if nonzero, by positivity of $Z$. Multiplication by 15 interchanges the two classes. This proves sufficiency as well. Both exceptional patterns can coexist, for example at $14544721$. If $p\equiv-1\bmod13$ as well as $1\bmod5$, the factor 13 divides both quotients and rules out both exceptional patterns.

## What would actually force a factor

The [controls](reviews/Reserve56.md) at 14544721 and 4415401 still miss after adding $7p+2$ and $2p+7$, both divisible by 9. The [script](../scripts/reserve_cover.py) checks all four forms. Both inputs admit Type II. Any proof relying on those four forms alone has to use an additional hypothesis.

For $\chi(u)=1$ the open issue is the possibility that every prime of $F$ has positive character. For $\chi(u)=-1$ there is always a negative prime, but a shortcut using every negative class has a built-in limitation. Write the odd part of $F$ as $LZ$ with $\chi(L)=1$. Then $\chi(Z)=-1$. Suppose the test tries $dx$ and its complement in $LZ$ for $d\mid L$ and covers every negative residue of $x$. Taking $x=Z$ already gives a hit of the form $dZ$ or $L/d$. This uses no factorization of $Z$. If those divisors miss, a rule relying on a prime factor of $Z$ must explain why that prime avoids the surviving class of $Z$ itself. The next test should produce a proper factor with that property or use the full QuickII exclusion.

## The remaining case as a quadratic form

**On paper, independently reviewed.** For a Mordell prime $p$ let $F$ be $14p+1$ or $p+14$. Every prime dividing $F$ has positive character $(-14/r)$ exactly when there exist coprime integers $x,y$ with
$$
F=x^2+14y^2\qquad\text{or}\qquad F=2x^2+7y^2.
$$
Thus when the 27 criterion applies, a miss gives a primitive representation. This is an alternate source of arithmetic data in the case the two linear targets fail on this form.

Indeed $F$ is odd and a nonzero square modulo 7. When every prime splits, lift a root of $-14$ at each prime power (the derivative is invertible) and combine to get $z^2\equiv-14\bmod F$. Then the integral form with coefficients $[F,2z,(z^2+14)/F]$ represents $F$ primitively at $(1,0)$. Reduce by integral changes of basis of determinant one. To see the bounds, take a shortest primitive vector as first basis vector and subtract a multiple of it from the second until the middle coefficient has absolute value at most the first. Thus $|b|\le a\le c$ and $3a^2\le4ac-b^2=56$. Testing $a=1,2,3,4$ gives $[1,0,14],[2,0,7],[3,\pm2,5]$. The last two represent only zero or nonsquares modulo 7 since they reduce to $3(x\pm5y)^2$. Conversely, primitivity makes $y$ a unit modulo $F$. In the two cases $x/y$ or $2x/y$ is a root of $-14$ there.

For $14p+1\equiv7\bmod8$, $y$ is odd. Changing the sign of $x$ as needed gives $x=14m+1$ in the first case or $x=14m+2$ in the second, with signed $m$. The resulting equations are
$$
p-y^2=2m(7m+1),\qquad\text{or}\qquad p=28m^2+8m+(y^2+1)/2 .
$$
Keep $(x,y)=1$. At $1201$, both representations occur with $(x,y)=(127,7),(86,17)$. At $1801$, $14p+1=15\cdot41^2$ has both imprimitive representations with $y=41$ and $m=-3,-6$, yet 41 is a negative prime. The examples check the representation argument alone.

The first factorization gives $p\equiv y^2$ modulo each factor, hence no new nonresidue from those factors alone when coprime to $p$. The open step is to use their relation to $y$ to construct a different linear row or a forbidden Type II divisor. This would still address only the indicated subfamily.

### A second primitive representation at odd valuation

**Paper consequence of the review.** If $e=v_3(F)$ is odd and positive, either primitive representation supplies both. In particular a miss with $27\mid F$ and $81\nmid F$ supplies a pair. The [controls](../scripts/reserve_cover.py) include $p=18169$, where
$$
14p+1=27\cdot9421=169^2+14\cdot127^2=2\cdot86^2+7\cdot185^2 .
$$

Set $D=3^e$. Construct $A,B$ with $2A^2+7B^2=D^2$ and $A\equiv B\equiv1\bmod3$. Start at $e=1$ with $(1,1)$. For $e\mapsto e+2$ take $(5A+14B,-4A+5B)$, multiplying the norm by 81. In particular $(A,B)=(19,1)$ at $e=3$.

From $x^2+14y^2=F$ use
$$
(X,Y)=(Ax+7By,Bx-2Ay)/D,\qquad 2X^2+7Y^2=F.
$$
Primitivity makes $x,y$ units at 3. Choose the sign of $x$ to make $Bx-2Ay$ divisible by 3. Its valuation is exactly $e$ since
$$(Bx-2Ay)(Bx+2Ay)=B^2 F-2D^2 y^2.$$
Thus $Y$ is a unit there and $X$ is integral by $B(Ax+7By)=A(Bx-2Ay)+D^2 y$. In reverse use
$$
(x,y)=(2AX+7BY,BX-AY)/D,\qquad
2(BX-AY)(BX+AY)=B^2F-D^2Y^2.
$$
Choose the sign of $X$ in the same way. Now $y$ is a unit and the first numerator times $B$ is $2A(BX-AY)+D^2Y$. The numerator matrices multiply to $D^2 I$, so both maps preserve primitivity away from 3 as well. The two representations are linked. They should not be counted as independent random choices.
