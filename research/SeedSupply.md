# Mixing both root supports still misses every completion

[Initial gcd idea](December12Components.md#how-the-choice-of-trial-multiplier-changes-the-search) · [Norm rerouting](../ESC/NormReroute.lean) · [Completion](Completion.md)

**Retire the unconditional fixed-support rule.** At the prime $p=8803369\equiv169\bmod840$ the least nonresidue is $E=41$. Both roots of $U^2+5E^2=0\bmod p$ are primitive with respect to $E$. The four forms factor as follows.

| $U$ | $U-E$ | $U+E$ |
|---:|---:|---:|
| 711776 | $3\cdot5\cdot23\cdot2063$ | $711817$ |
| 8091593 | $2^5\cdot3\cdot7\cdot12041$ | $2\cdot4045817$ |

Allow **any** product of primes from the four forms and $E$, with arbitrary exponents and mixing between roots. No such positive offset $s=4K-p$ admits any completion
$$4/p=1/K+1/y+1/z.$$
This includes every choice of trial multiplier and complement under norm rerouting. For $s<p$, it excludes $D\mid K^2$, $s\mid p^2+4D$ even without constraints on $D$ other than divisibility. Every offset through 103 misses, including offsets outside the listed support. QuickII first succeeds at index 27 with a fixed divisor 121 at 107. Thus the example leaves open a rule assuming **full** failure of QuickII.

## Why the unbounded test is finite

For any prime $p\equiv1\bmod4$, $p\ge5$, take a positive offset $s$ coprime to $p$. Then $s\equiv3\bmod4$ and $K=(p+s)/4$ is coprime to $ps$. In any completion the positive factors $sy-pK,sz-pK$ multiply to $(pK)^2$. Distribute the two copies of $p$ between them. When each receives one, write the factors as $pR,pD$ with $RD=K^2$. Both $4R+p$ and $4D+p$ are divisible by $s$ and their quotients are 3 modulo 4. Hence $s>p$ is impossible since then $(p+s)^2=16RD\ge(3s-p)^2>(p+s)^2$.

Otherwise write the factors as $p^2R,D$ in some order. Then $RD=K^2$, $s\mid4R+1$, $s\mid4D+p^2$, and the first quotient is 3 modulo 4. If $s\ge2p^2$, this gives
$$
(11s/10)^2\ge(p+s)^2=16RD\ge(3s-1)(s-p^2)\ge (3s-1)s/2,
$$
impossible for $s\ge50$. Thus only $s<2p^2$ need inspection. In the rerouting test alone the congruence for $D$ implies that for $R=K^2/D$ by $16RD\equiv p^2\bmod s$ and coprimality.

## The exact loss of precision at 3

For a primitive seed put $pn=U^2+5E^2$. If $s$ divides $U-E$ or $U+E$, is odd and coprime to $p$, then
$$\gcd(n,s)=\gcd(6E^2,s)=\gcd(3,s).$$
Consequently the proposed test $s\mid9E^4+Dn^2$ loses precision at 3. Writing $s=3^a t$, $3\nmid t$, gives the exact equivalence
$$
s\mid p^2+4D\quad\Longleftrightarrow\quad
t\mid 9E^4+Dn^2,\qquad 3^a\mid p^2+4D.
$$
At $a=1$ the second requirement is $D\equiv2\bmod3$. At $a\ge2$, $n/3$ is a unit modulo $3^a$. Set $B=(U^2-E^2)/s$. The second requirement can be tested without $p$ as
$$3^a\mid (2E^2+B s/3)^2+4D(n/3)^2$$
by $pn/3=2E^2+Bs/3$. The correction is relevant even at this example, where both norm quotients are multiples of 3. This identity requires a divisor of one form, unlike the enlarged support used for falsification.

## Reproduction outside Lean

The two root supports alone yield 358 short offsets. Adding 41 gives 553 short offsets and 17003 offsets in the entire necessary range, with 1817841 divisors tested.

~~~python
from math import gcd
from sympy import divisors, factorint, isprime
p, E = 8803369, 41
assert isprime(p) and p % 840 == 169
assert next(a for a in range(2,p) if pow(a,p//2,p)==p-1) == E
roots = [711776,8091593]
assert sum(roots)==p
F = set()
for u in roots:
    assert gcd(u,E)==1 and (u*u+5*E*E)%p==0
    for n in (u-E,u+E):
        F.update(factorint(n))
F.remove(2)
assert F=={3,5,7,23,2063,12041,711817,4045817}

def offsets(factors, bound):
    L = [1]
    for q in sorted(factors):
        for n in L.copy():
            while n*q<bound:
                n *= q
                L.append(n)
    return [s for s in L if s%4==3]

assert len(offsets(F,p))==358
S = offsets(F|{E},2*p*p)
assert len(S)==17003 and sum(s<p for s in S)==553
count = 0
for s in S:
    K = (p+s)//4
    ds = [1]
    for q,m in factorint(K).items():
        ds = [d*q**j for d in ds for j in range(2*m+1)]
    count += len(ds)
    assert all((4*d+1)%s and (4*d+p)%s for d in ds)
assert count==1817841
for i in range(1,27):
    s = 4*i-1
    assert all((4*r+p)%s for r in divisors(i*i))
    assert all((4*d+p)%s and (4*d+1)%s for d in divisors((p//4+i)**2))
assert (p//4+27)**2%121==0 and (4*121+p)%107==0
~~~

The December 13 scan checked [OpenAI's release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1), [Lean projects](https://github.com/search?q=erdos-straus+language%3ALean&type=repositories), [AI projects](https://github.com/search?q=erdos-straus+AI&type=repositories) and [notebooks](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). General search, [arXiv](https://export.arxiv.org/api/query?search_query=all:%22Erdos-Straus%22) and supplemental root-distribution queries were rate limited or timed out. The prime is from the project's [earlier late-index controls](Remaining.md). The support test is independent of external claims.
