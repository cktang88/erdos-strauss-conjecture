# Two short searches miss both negative-prime rows

[Exact theorem](../ESC/Negative.lean) · [Supplied primes](GlobalII.md) · [Earlier union](Union.md)

**Both proposed cutoffs fail.** For each prime $p$ in the six residual classes let $d,L$ be the first two prime nonresidues. Write $Q$ for all negative prime factors of $p+4di^2$, $0<2i<L$. Use every $q\in\{d\}\cup Q$ on both rows of `ESC.Negative`. The first simultaneous misses in increasing order of $p$ are as follows. These are finite checks outside Lean.

| Required range | First miss $p$ | $d$ | $L$ | First fixed $t$ | First reciprocal $t$ |
|---|---:|---:|---:|---:|---:|
| $t<4d$ | 5209 | 11 | 17 | 47 | 335 |
| $t<4d^2$ | 1449001 | 13 | 17 | 1175 | 2371 |

The same cutoff applies to every supplied prime and depends on $d$. The examples allow later hits in these rows. They leave a search using $4q^2$ separately for each $q$ undecided.

## What is tested

Let $t=4j-1>0$. On the fixed row put $B=(p+t)/4$ with $t<p$. On the reciprocal row put $B=K_t=(pt+1)/4$ with $t<p^2$. Write $c$ for the remaining multiplier, reserving $d$ for the least nonresidue. Each row requires
$$
B=quvc,\quad t\mid u+qv,\quad J(uv,p)=1,
$$
with $u,v,c>0$. The reciprocal row also requires $J(c,p)=-1$.

First $q\mid B$ forces $t\equiv-p$ or $-p^{-1}\pmod q$ respectively, leaving one progression of step $4q$. For $m=B/q$ the arithmetic test before checking characters is exactly
$$
R\mid m^2,\qquad R\equiv-B\pmod t .
$$
Indeed take $R=mu/v$. Conversely with $g=\gcd(R,m)$ take $u=R/g,v=m/g$. Then $uv\mid m$ by prime valuations, and $R+B=g(u+qv)$ with $g$ coprime to $t$. This last coprimality follows from $\gcd(t,B)=1$ on both rows. The code verifies all required signs whenever it accepts. For the two misses, even the arithmetic tests alone fail.

## The obstruction at 1449001

Here $p\equiv1\pmod{840}$ and
$$
Q=\{131,443,991,29581,131959,1449209,1450873,1452329\}.
$$
For $d=13$ the candidate offsets are $31+52k$ and $47+52k$ for $0\le k<13$ on the fixed and reciprocal rows respectively. Among the supplied primes only $(t,q)=(383,131),(495,443)$ on the fixed row and $(275,131)$ on the reciprocal row survive the progression test below 676. The 15 fixed candidates contribute 609 divisors across their $m^2$ lists. The 14 reciprocal candidates contribute 912. All fail. Even extending the fixed row through the full $t<p$ gives no hit with $q\in Q$ alone.

The following witnesses use $(t,q,u,v,c)$. Each listed $t$ is the first on its row for its indicated candidate set.

| $p$ | Row | Least prime alone | Least and supplied primes |
|---:|---|---|---|
| 5209 | Fixed | $(71,11,5,6,4)$ | $(47,73,1,9,2)$ |
| 5209 | Reciprocal | $(471,11,20,41,68)$ | $(335,17,7,39,94)$ |
| 1449001 | Fixed | $(1175,13,83,84,4)$ | $(1175,13,83,84,4)$ |
| 1449001 | Reciprocal | $(2439,13,7304,1,9305)$ | $(2371,131,9353,1,701)$ |

At $1449001$ allowing other negative primes gives a reciprocal hit $(7,563,1,2,2252)$ and a fixed hit $(11,7103,3,1,17)$. The [previous union](Union.md) also works early at $t=83$, $x=362271$, $q=13$, since $3,p\mid px/q$ and $83\mid 3+13p$. Here $p$ cannot be used as a factor of $x/q$. Thus the prefix failure is compatible with that search.

## Reproduction

This Python 3.8+ check uses SymPy. The first loop certifies the examples and first later hits. The second loop tests minimality of the two input primes in the stated classes.

```python
from math import gcd
from sympy import factorint, primerange

def negative(p,q):
    return pow(q,p//2,p)==p-1

def supply(p):
    nr = (q for q in primerange(11,p) if negative(p,q))
    d,L = next(nr), next(nr)
    Q = {q for i in range(1,(L+1)//2) for q in factorint(p+4*d*i*i)
         if negative(p,q)}
    return d,L,sorted(Q)

def trial(p, q, reciprocal, bound):
    # t=4j-1, j in a single residue class modulo q
    r = -pow(p,-1,q) if reciprocal else -p
    j = ((1+r)*pow(4,-1,q))%q or q
    cap = min(bound, p*p if reciprocal else p)
    pairs = total = 0
    for t in range(4*j-1, cap, 4*q):
        B = (p*t+1 if reciprocal else p+t)//4
        assert B%q == 0
        pairs += 1
        m = B//q
        ds = [1]
        for a,e in factorint(m).items():
            ds = [z*a**i for z in ds for i in range(2*e+1)]
        total += len(ds)
        for R in ds:
            if (R+B)%t: continue
            g = gcd(R,m)
            u,v = R//g,m//g
            assert m%(u*v)==0 and (u+q*v)%t==0
            c = m//(u*v)
            assert pow(u*v,p//2,p)==1 and (not reciprocal or negative(p,c))
            return (t,q,u,v,c),pairs,total
    return None,pairs,total

for p in (5209,1449001):
    d,L,Q = supply(p)
    H = 4*d if p==5209 else 4*d*d
    print(p,d,L,Q)
    for row in (False,True):
        checks = [trial(p,q,row,H) for q in [d]+Q]
        assert not any(h for h,n,s in checks)
        print(sum(n for h,n,s in checks),sum(s for h,n,s in checks))
        print(trial(p,d,row,2440)[0])
        print(min(h for q in [d]+Q if (h:=trial(p,q,row,2440)[0])))
    if p==1449001:
        assert not any(trial(p,q,False,p)[0] for q in Q)

first = {}
for p in primerange(2,1449002):
    if p%840 not in (1,121,169,289,361,529):continue
    d,L,Q = supply(p)
    for e in (1,2):
        if e in first:continue
        if not any(trial(p,q,row,4*d**e)[0] for q in [d]+Q for row in (False,True)):
            first[e] = p
assert first == {1:5209,2:1449001}
```

I also checked the misses by directly enumerating $u\mid m$ then $v\mid m/u$ on every candidate row. At $5209$ there are three fixed and one reciprocal candidate below 44.

## Related work checked December 12, 2026 UTC

[Newton](https://doi.org/10.5281/zenodo.23760689) and [Liu](https://doi.org/10.5281/zenodo.24885066) study nonresidue factors and divisor ratios. [Bebeshin](https://doi.org/10.5281/zenodo.24618672) prescribes patterns at nonresidue shifts. Here the prime being prescribed divides $B$ and is coprime to $t$. [The small-modulus search](https://github.com/Aditya-Origin/erdos-straus-qmin/tree/eeb44f691199aab8ec5b2911f54087e3f270b0b6), [Hughes's AI-assisted Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and [the computational notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) have different restrictions. The bounds here concern the specified union and give no obstruction to the full equivalence.
