# How many new negative primes can a block force?

[Lean proof](../ESC/Avoid.lean) · [Original progression](SecondPrime.md) · [Conditional Jacobsthal transfer](../ESC/OpenAITransfer.lean)

**Every 127 consecutive indices give at least 27 distinct negative primes at least 127.** This is unconditional on a Mordell input. The same block can have no hits on any of those selected rows. In fact excluding a single negative prime from the cofactor can eliminate all successful rows of the progression in the usual search bounds.

## An explicit finite estimate

Assume $p$ odd, $J(q,p)=-1$ and $pt+1=4qm$. Write $t_j=t+4qj$, so $K_{t_j}=(pt_j+1)/4=q(m+pj)$. Each cofactor has character $-1$ at $p$. Let $S$ be any finite set of primes. In every block $A\le j<A+B$ of positive length at least
$$
B-\sum_{r\in S}\left(1+\left\lfloor\frac{B-1}{r}\right\rfloor\right)
$$
indices have cofactors avoiding all of $S$. Indeed two indices with $r$ dividing the cofactor differ by a multiple of $r$, since $r$ cannot divide $p$ as well. Each length-$r$ piece of the block therefore contains at most one such index. Subtract the sum of the individual upper bounds. In Lean `escape` counts the survivors and `fresh` supplies a negative prime outside the prime divisors of any $N>0$ when the displayed lower bound for that list is positive. The bound can be vacuous.

If negative primes start at or above $L$, take all primes in $[L,B)$ as $S$. Each survivor now supplies a prime $r\ge B$ of negative character, and no such prime can repeat in the block. For the six Mordell classes, $L=11$ works. The sum at $B=127$ is 100 by kernel computation. Thus even after excluding any additional 26 primes, some negative factor remains available outside the excluded list. This last counting inference concerns the selected factor only. Other factors of its cofactor may belong to the additional list.

For $A=0$, $t<4q$ and $p>1$, `initial` gives $m+pj=rh$ with $0<h<p$ and $J(h,p)=1$ at all 27 selected indices. This extends the [previous spacing estimate](../ESC/SecondPrime.lean) when the least nonresidue is small. No upper bound on $r$ itself is claimed.

## Obstruction to using the same row

For $p=2521$, $q=11$, $t=27$, $m=1547$, consider any $j\ge0$. Test opposite divisors modulo $t_j$ in either $pX_{t_j}=p(p+t_j)/4$ or $K_{t_j}$. Both tests allow arbitrary divisors separately. These cover the more restrictive product tests on those same rows.

Every hit yields a solution with a *specified* denominator. For $a,b\mid n$ and $z\mid a+b$, put $k=(a+b)/z$. Then $z/n=1/(kn/a)+1/(kn/b)$. The remainder $4/p-1/X_z$ is $z/(pX_z)$, and $4/p-1/(pK_z)$ is $z/K_z$. Hence the specified denominator is respectively $X_z$ or $pK_z$. The next finite computation on paper and in Python covers even arbitrarily large $j$.

Enumerating the nine sorted solutions and checking **every** denominator gives the following necessary candidates, with duplicates removed.

| Test | $j$ | $t_j$ | Specified denominator | Negative prime dividing $m+pj$ |
|---|---:|---:|---:|---:|
| $K$ | 0 | 27 | 42899857 | 17 |
| $pX$ | 1661 | 73111 | 18908 | 16363 |
| $pX$ | 2166627 | 95331615 | 23833534 | 2731034107 |

* Restricting the fixed test to $t_j<p$, only the first candidate remains. It succeeds with $17+91=4\cdot27$. Avoiding 17 in the cofactor therefore eliminates all hits, even allowing the reciprocal test without a cutoff.
* Dropping both cutoffs, avoiding those three negative primes still eliminates every hit. Yet the cost for this list at 127 is just 10. In any such block at least 117 positions avoid them.
* Changing the offset matters. From $j=59$ the cofactor $150286=2\cdot163\cdot461$ supplies the negative prime 163. It divides $X_{87}=652$, where $2,2521$ divide $pX_{87}$ and $2+2521=29\cdot87$. This is a hit with the extra factor $p$ allowed.

This example concerns one starting $q$ on a solvable prime. It makes no assertion that the five conditions in [Core](Leaves.md) can hold. It rejects an inference from freshness alone to a hit at the same offset.

### Reproduction outside Lean

For a sorted triple $x\le y\le w$, $p/4<x\le 3p/4$. Writing $u=4x-p$ and $b=px$, both factors of $(uy-b)(uw-b)=b^2$ are positive. The smaller lies at most at $b$, so the loop is exhaustive.

```python
from sympy import divisors, isprime

p, q, t, m = 2521, 11, 27, 1547
assert p*t+1 == 4*q*m and isprime(p)
sol = set()
for x in range(p//4+1, 3*p//4+1):
    u, b = 4*x-p, p*x
    for d in divisors(b*b):
        if d > b:
            break
        y, r = divmod(b+d, u)
        w, s = divmod(b+b*b//d, u)
        if r == s == 0 and x <= y <= w:
            sol.add((x, y, w))
assert len(sol) == 9
cand = set()
for triple in sol:
    for x in triple:
        z = 4*x-p
        if z % (4*q) == t:
            cand.add(("X", (z-t)//(4*q), x))
        if x % p == 0:
            z, r = divmod(4*(x//p)-1, p)
            if r == 0 and z % (4*q) == t:
                cand.add(("K", (z-t)//(4*q), x))
assert cand == {("K",0,42899857), ("X",1661,18908), ("X",2166627,23833534)}
for j, r in [(0,17), (1661,16363), (2166627,2731034107), (59,163)]:
    assert isprime(r) and pow(r,p//2,p) == p-1 and (m+p*j)%r == 0
```

## Source checks on December 12, 2026 in Chicago

[OpenAI's result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean#L56-L62) gives the uniform Jacobsthal target $h(k)\ll k^2/(\log\log(3k))^2$. [Banthia's December 4 note](https://github.com/anotb/erdos-687-log-gain/tree/b5e2cfeb5216af2e9948e33499ce98f4f9637132) reports a stronger asymptotic $h(k)\ll k^2/(\log k)^{1/8}$. The [Lean statement](https://github.com/anotb/erdos-687-log-gain/blob/b5e2cfeb5216af2e9948e33499ce98f4f9637132/lean434/GeneralKExact.lean#L16-L26) is a big-O result at infinity. It does not specify a usable numerical length at $k=26$. Neither development was rebuilt or imported. Our estimate uses the actual primes, including their lower bound, and makes no improvement to the uniform asymptotic theorem.

The search included arXiv, OpenAlex, [new exact covering computations](https://doi.org/10.5281/zenodo.25107681), [the Lean sieve archive](https://github.com/lluiseriksson/erdos-687-jacobsthal-sieve-barriers/tree/37a4ff9e584fb803a565d4d6ad402c1b853343a2), [recent Mordell formalizations](https://github.com/Adeel-19U/erdos-straus-lean/tree/e230a479cdfe023b193949850f746c7f0a1178c4), [depth computations](https://github.com/DiVitoTommaso/egyptian-fractions-depth/tree/175b2921309137a98f9bc0351b0752f479b43ae5) and [the corridor notebook repository](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). None supplies a same-offset implication used here.
