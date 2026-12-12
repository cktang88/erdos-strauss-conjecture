# Review of divisor exchange

**December 12, 2026 UTC.** I found no gap in [Linear.lean](../../ESC/Linear.lean) or its [interpretation](../Linear.md). I checked revisions with SHA-256 prefixes `fa0438b995db` and `d0e281010179`, respectively. All six theorems elaborated with Lean 4.36.0. The axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Hypotheses and limits

For $m\mid s+p$, split any $y\mid sv$ as $y=bz$ with $b\mid s$ and $z\mid v$. One explicit split takes $b=\gcd(y,s)$. Then $z=y/b$ is coprime to $t=s/b$, so $z\mid tv$ forces $z\mid v$. No coprimality of $s,v$ is necessary. Now

$$t(y+1) = sz+t \equiv t-pz \pmod m.$$

Cancelling $t$ is justified because $m\mid s+p$ and $\gcd(s,p)=1$. Dropping coprimality in the standalone exchange lemma could break that implication. For $(p,s,v,m)=(6,2,1,4)$, $t=2,z=1$ meet the congruence but neither divisor of $2$ is $-1$ modulo $4$.

The normalization in `reduced_iff` preserves $s\mid ap+u$ by the identity $a(s+p)+u=u(4A^2d+1)$. This avoids cancelling $g=\gcd(U,A)$ modulo $s$. The common coefficient becomes $g^2d$. Under failure of `QuickII`, `separated` excludes every exchange at the reduced pair. In particular $ua\mid M$ would give the forbidden exchange $t=z=1$. For the reverse implication, the linear divisibilities and $s<p$ already give $2ua<p$ and a Type I witness. The extra separation conditions are unnecessary in this direction. No existence statement follows for an input at which both Type II rows fail.

[Dahan, §§2–3](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L338-L354) studies related cofactor symmetries. His dihedral argument there specializes the residue of $ap+u$ using $u\mid6$. The exchange identity uses a specified divisor $s\equiv-p\pmod{4ua}$ and needs no such restriction. [Jiang's abstract](https://arxiv.org/abs/2609.09204v2) mentions dual classes for fixed denominators. That entry carries an error notice and no result from it was needed.

## Independent arithmetic checks

Both $1201$ and $2521$ pass the three initial exclusions and first succeed in the two-row test at index 6. At $(p,u,a,s)=(2521,4,3,23)$, enumerating the divisor pairs gives only $(t,z)=(23,47)$ and $y=47$. At $(1201,18,1,23)$ both sets of successful exchanges and Type II divisors are empty, while $(u,a)=(6,1)$ succeeds with $y=71$. These examples separate a single pair from a whole prime.

I also tested all 7,356 positive factorizations with $p<3000$ prime, $p\equiv1\pmod4$, $0<s<p$, $4ua\mid s+p$ and $s\mid ap+u$. Of these, 1,872 admit an exchange. The 1,359 cases with $\gcd(s,v)>1$ include 376 successes. This compares the full sets of divisors produced in the two directions. These finite counts are Python checks.

```python
from functools import cache
from math import gcd, isqrt

@cache
def D(x):
    return {q for k in range(1, isqrt(x)+1) if x % k == 0 for q in (k, x//k)}

total = hits = shared = both = 0
for p in range(5, 3000, 4):
    if len(D(p)) != 2:
        continue
    for s in range(3, p, 4):
        x = (s+p)//4
        for u in D(x):
            for a in D(x//u):
                if (a*p+u) % s:
                    continue
                v, m = (a*p+u)//s, 4*u*a
                Y = {y for y in D(s*v) if (y+1) % m == 0}
                E = {(s//t)*z for t in D(s) for z in D(v) if (p*z-t) % m == 0}
                assert Y == E
                total += 1
                hits += bool(Y)
                shared += gcd(s,v) > 1
                both += gcd(s,v) > 1 and bool(Y)
print(total, hits, shared, both)
```
