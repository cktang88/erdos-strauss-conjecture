# Independent review of the supplied primes at 12721

December 12, 2026 UTC. [Supply](../Supply.md), SHA-256 prefix `a1559090ca28`.

**Confirmed.** I ran the displayed Python code and independently recovered the same set of 40 sorted triples, with 23 different smallest denominators and 89 distinct denominators overall. Exactly 27 triples have one denominator divisible by $p$ and 13 have two. None of the supplied primes divides a denominator or its offset. Since none equals $p$, none can be the negative prime taken from $pa$ in the [ratio test](../Coupled.md) at a successful denominator $a$.

## Independent enumeration

Write $x\le y\le w$, put $t=4x-p$, $B=px$, and write $y=ga$, $w=gc$ with $\gcd(a,c)=1$. Then

$$t g a c=B(a+c).$$

Coprimality gives $ac\mid B$. Also $\gcd(t,B)=1$ because $p$ is odd prime and $p/4<x\le3p/4<p$. Thus $t\mid a+c$ and $g=(B/(ac))((a+c)/t)$. Conversely every such choice with $x\le ga\le gc$ works. This checks completeness using divisors of $B$ and coprime ratios.

```python
from math import gcd
from sympy import divisors, factorint, isprime, legendre_symbol

p = 12721
assert isprime(p)
assert [r for r in range(1, 18) if legendre_symbol(r, p) == -1] == [13, 17]
Q = []
for i in range(1, 9):
    N = p + 52*i*i
    q, = [q for q in factorint(N) if legendre_symbol(q, p) == -1]
    Q.append(q)
    assert all((z+1) % (52*i) for z in divisors(N))

S = set()
for x in range(p//4+1, 3*p//4+1):
    t, B = 4*x-p, p*x
    for a in divisors(B):
        if a*a > B:
            break
        for c in divisors(B//a):
            if c < a or (a+c) % t or gcd(a, c) > 1:
                continue
            g = (B//(a*c))*((a+c)//t)
            if x <= g*a:
                S.add((x, g*a, g*c))
assert len(S) == 40
assert all(a % q and (4*a-p) % q for row in S for a in row for q in Q)
```

The negative primes and cofactors agree with all eight rows. The lexicographically first triple is $(3185,2132442,6646064697090)$, so $13\mid3185$ illustrates why the exclusion is specific to the supplied primes. The example has Type II solutions. Consequently it cannot refute a statement conditional on the failure of all Type II tests.

I refreshed arXiv and GitHub before this review, including [Dahan's dual forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex), [the fixed-shift Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and [a finite search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). The finite calculation uses the local [supply range](../GlobalII.md).
