# How large can a reciprocal factor be at its own dual hit?

The [dual test](../TwoShift.md) asks for $r\mid h^2$ with $4h-1\mid p+4r$. Compare [Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L241-L270) and the [earlier divisor splitting](../Adaptive.md). This paper argument concerns the special case $z=4h-1\mid K=(pt+1)/4$ where $t\equiv3\pmod4$ is positive and no divisor of $K$ is $-1$ modulo $t$. That last exclusion is only at this offset.

**For $t\ge19$, a dual hit at this $h$ forces $12z\le(t-1)(t-9)$. If $z$ is prime, the stronger alternative $z\le t-4$ or $24z<(t-3)^2$ holds at all offsets.** A bigger supplied prime may still be useful on other rows.

## Derivation

Reduce $r/h=a/b$ to lowest terms. Then $h=wab$ and $r=wa^2$ for an integer $w>0$, since writing $h=db,r=da$ gives $a\mid db^2$, hence $a\mid d$. Modulo $z$ we have $pt=-1$, $4h=1$ and $4rb=a$. Since $t,b$ are units, the dual test is exactly $ta\equiv b\pmod z$. Also $b\le h<z$. Equality $ta=b$ would give $t\mid h$ and $z\equiv-1\pmod t$, a forbidden divisor of $K$. Hence
$$ta-b=kz,\quad k>0,\qquad a(t-4wbk)=b-k.$$
The case $b=k$ is impossible modulo 4. For $b<k$ write $k=b+aj$. Then $t=4wb^2+jz$, $j>0$, so $z\le t-4$. For $b>k$ put $D=(b-k)/a=t-4wbk\ge3$ since $D\equiv3\pmod4$. Therefore
$$z+1=4wb(b-k)/D\le(t-3)(t-7)/12.$$
Indeed $4wb\le t-3$ and $b-k\le(t-3)/4-1$. For $t\ge19$ the difference $(t-1)(t-9)-12(t-4)=(t-3)(t-19)$ is nonnegative.

If $D=3$ and $w=k=1$, the equality family has $b=3a+1$, $t=12a+7$ and $z=(2a+1)(6a-1)$ composite. In every other case with $b>k$, $wk^2D\ge6$ gives
$$(t-3)^2\ge16w^2b^2k^2>4wk^2D(z+1)\ge24(z+1).$$
No optimality for prime $z$ is claimed.

## Direct checks

Both examples have $p\equiv1\pmod{840}$ prime and $12h^2\le p-1$. The first attains the composite bound, and the second exhibits a prime factor with $z>t$.

```python
from sympy import isprime, divisors
for p,t,h,r in [(669481,67,80,25), (355321,83,60,18)]:
    z,K = 4*h-1, (p*t+1)//4
    assert isprime(p) and p%840 == 1 and 12*h*h <= p-1
    assert K%z == 0 and all(d%t != t-1 for d in divisors(K))
    assert h*h%r == 0 and (p+4*r)%z == 0
    assert isprime(z) == (t==83)
    assert (12*z == (t-1)*(t-9)) == (t==67)
```

## Sharpness of the asymptotic composite coefficient

The equality family really occurs for arbitrarily large $t$ under the stated local hypotheses, by a one-dimensional version of the [rough cofactor argument](../FreshBarrier.md). This part uses the classical [fundamental lemma and Bombieri–Vinogradov](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf), not simultaneous primality.

Take any sufficiently large multiple $a$ of 420, with $t,z$ as above. Then $t\equiv7\pmod{1680}$ and $\gcd(z,1680t)=1$ by the formulas for $t,z$. Impose
$$p\equiv1\pmod{\operatorname{lcm}(1680,t)},\qquad pt+1\equiv8z\pmod{z^2}.$$
This is a reduced progression modulo $M=\operatorname{lcm}(1680,t)z^2$. Write $K=2zm$ with $m=(pt+1)/(8z)$. Then $m$ is a unit at all primes of $M$ and $m\equiv6^{-1}\pmod t$ since $4z\equiv3\pmod t$. Integrality and oddness follow from $pt+1\equiv8\pmod{16}$. At 3, 5 and 7 the numerator is 8 modulo the prime.

No divisor of $K$ obtained by using $m$ as a whole or omitting it is $-1$ modulo $t$. Otherwise for some $d\mid z$,
$$Dd\equiv-C\pmod t,\qquad (D,C)\in\{(1,1),(2,1),(1,6),(1,3)\}.$$
Since $D\le2$ this is impossible if $d\le\sqrt z$. Else $e=z/d<\sqrt z$ satisfies $4Ce+3D=ut$ for a bounded positive integer $u$. Then
$$e\mid(3D-u)(3D-9u)$$
by multiplying $12z=(t-1)(t-9)$ by $u^2$. But $e\ge(t-6)/24$ grows, hence $u=3D$ since $D$ is 1 or 2. This would give $d=C(t-9)/(9D)$, not an integer since $t\equiv1\pmod3$ and $9\nmid C$.

For completeness fix $a$ first and take $Z<p\le2Z$ with $Z$ arbitrarily large. Sieve the progression primes to keep $m$ free of prime factors $\le Z^\eta$ with a sufficiently small absolute $\eta>0$. Outside $M$ there is one nonzero root in $p$ per prime. As in [FreshBarrier](../FreshBarrier.md), the lower sieve at level $Z^{1/3}$ gives $\gg Z/(\varphi(M)\log^2 Z)$ such primes, uniformly in the constant with threshold depending on $M$.

Any remaining forbidden divisor must be $d_0 m' r$, where $d_0\mid2z$, $m=n r l$, $m'\mid n$ and $r,l$ are prime occurrences above $Z^\eta$. Indeed it uses some but not all prime occurrences of $m$. For fixed $n,m',d_0$, $r$ is fixed modulo $t$. For fixed $n,r$, the requirement $nr\mid m$ fixes $p$ modulo $Mnr$ in the progression, and $T=Z/(Mnr)> Z^{\eta/2}$ eventually since $l>Z^\eta$. The upper sieve on $p,m/(nr)$ has two distinct roots per sieving prime outside $M$ up to $Z^{\eta/C_0}$ for sufficiently large constant $C_0$. At level $Z^{\eta/4}$ this gives $\ll T(\log(2t)/\log Z)^2$ since $M$ is polynomial in $t$. Rounding errors are negligible exactly as in the [sieve review](FreshBarrier.md). There are $O_\eta(1)$ divisors $m'$ and the reciprocal sum over rough $n$ is $O_\eta(1)$ by Mertens. For fixed $t$, the reciprocal sum of $r$ in a specified reduced class between $Z^\eta$ and $2Z$ is $O_\eta(1/\varphi(t))$ eventually by the prime number theorem in progressions. Thus the fraction removed is
$$\ll_\eta \tau(2z)(\log(2t))^2/\varphi(t)=o(1)$$
as $t$ grows with the threshold on $Z$ taken separately for each $t$. Some primes remain. The dual hit uses $r=a^2$ in the initial notation. This realizes $z/t^2\to1/12$ with no $-1$ divisor at that specific reciprocal offset. It gives no simultaneous failure elsewhere.
