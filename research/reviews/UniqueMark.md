# Referee check of unique marks

**Pass.** Replayed [UniqueMark.lean](../../ESC/UniqueMark.lean) at SHA-256 prefix `852ec9eef4ac` against [Minimum](../../ESC/Minimum.lean). The three public results use only `propext`, `Classical.choice` and `Quot.sound`.

The gap is positive, so $\rho=0$ cannot divide its square. With $g=\gcd(s,t)$ the lcm is $gxy$, giving $g\mid b$ even for nonsquarefree labels. This factor is essential to the final contradiction. In the Vieta step, $y+z=(2+4ab)x$ and $yz=x^2+4a$ ensure strict positivity and preserve the shared residue modulo 4. The stopping identity $(y-x)(z-x)=4a(1-bx^2)$ covers equality. The conclusion $x=1$ applies only there. For instance $(a,b,x,y)=(1,1,5,29)$ descends to $(1,5)$.

The [residue count](../UniqueMark.md) is correct for fixed $\rho$ over integers $M$. I independently enumerated $1\le\rho<250$, testing $s\mid j+\rho$ directly and then $\rho\mid(M+j)^2$ for a full period. All distinct label counts matched distinct residue counts. At $\rho=2156$, the eight labels $3,15,23,75,115,375,575,2875$ give eight distinct classes modulo $C=154$.

## Consequence for the least target, on paper

Let $s=4j-1$ be marked, $t=(4\rho+1)/s$ and $p=4M+1$. The complementary label $t$ is also 3 modulo 4. The two classes $-s,-t$ for $p$ are inverses modulo $4C$, since $C\mid\rho$. By uniqueness they coincide exactly when $s=t$. Thus
$$
s=t\iff 4C\mid p^2-1\iff C\mid M(p+1)
\iff \rho\mid M^2(p+1)^2\iff T_M(\rho)\mid(p+1)^2.
$$
The last equivalence uses `leastTarget_dvd_iff`. When this happens, $\rho=2j(2j-1)$. Therefore $j\mid(M+j)^2$ implies $j\mid M^2$, giving
$$
T_M(\rho)\le 2(2j-1)<p\qquad (j\le M).
$$
In particular every mark with minimum at least $p$ must have a different complementary label and a prime power of its minimum absent from $(p+1)^2$. This concerns the minimum, since a nonminimal presentation can cost more.

## Prime inputs, on paper

For fixed $\rho$, among primes $p\equiv1\pmod{840}$ the prime number theorem in progressions gives relative density
$$
\#\{s\mid 4\rho+1:s\equiv3\bmod4,\ \gcd(210,C)\mid(s+1)/4\}
\frac{\varphi(840)}{\varphi(\operatorname{lcm}(840,4C))}.
$$
Indeed $p\equiv-s\pmod{4C}$ is a unit class. The gcd test is exactly CRT compatibility, and disjointness survives restriction. For $\rho=2156$ this gives zero, whereas for $\rho=11$ it gives $1/5$. This calculation gives no independence across different divisors.
