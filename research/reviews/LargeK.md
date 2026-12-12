# Independent review of descent at a large reciprocal index

**Verdict, December 12, 2026 UTC.** I found no gap in [LargeK.md](../LargeK.md) at SHA-256 prefix `b20b30ee91a9`. I reproduced the counts and checked a stronger limitation. For the prime $2479801$, retaining $q=1069$ rules out **the entire fixed row** as well as every smaller reciprocal index. Other negative primes work much earlier. This is a restriction on preserving a chosen prime, with no assumption of global Type II failure.

## The swap and the reconstruction

Coprimality with $t$ follows from $pt+1=4avd$. Since $t\equiv3\pmod4$, the factors $a,v$ cannot coincide. Sorting them gives $0<s<p$ by $st=4a^2d+1$ and $(p-s)t=4ad(v-a)-2$. Also $R\le x^2$ and $x<p/2$, so $t=(4R+1)/s<p^2$ as required in [the reciprocal branch](../../ESC/Negative.lean).

For $t\ge p$, $s\ge3$ gives $sp-1>p+s$ and hence $R>x>B$. The identity
$$
-4B\equiv16RB\equiv p^2\pmod s
$$
makes $s\mid4B+1$ equivalent to $s\mid p^2-1$. Since $B\le x-1$, a successful swap satisfies $st'\le p+s-3<sp$. The relation $sv'=pu+a$ implies $v'>u$, so the new factors are already in the smaller-first orientation. At $p=1009,s=3$, the witness $(t,u,a,d,v)=(3711,1,11,23,3700)$ swaps to $(31,11,1,23,340)$. At the obstruction $s=279$ one has $(p^2-1)\bmod s=168$ and $(4B+1)\bmod s=111$, so the swap fails.

At fixed $s$, reducing $R/x$ to $a_0/u_0$ forces $(A,U)=k(a_0,u_0)$. From $R\mid x^2$ it follows that $a_0\mid\gcd(R,x)$, giving exactly the square divisors $k^2$ in the note. A repeated partial product modulo $s$ can be cancelled because $4R\equiv-1\pmod s$. Thus the obstruction $\Omega(R)<\varphi(s)$ follows for a witness minimal at that offset. It supplies no descent when all those residues differ.

## Checking the enumeration

I reran the displayed Python check, obtaining 109 witnesses at 74 offsets and 65 indices. I also enumerated the following independent parameter ranges, without decomposing a square divisor or using a gcd.

1. For each $p/4<x<p/2$ put $S=4x-p$. Enumerate $U\mid x$, then $A\mid x/U$, and set $D=x/(UA)$.
2. Keep integral $T=(4A(x/U)+1)/S$ and put $V=TU-A$. I checked $A<V$ and $pT+1=4ADV$ directly.

This gives 116 oriented witnesses in total, 11 with $T\ge p$. Precisely 109 have $T<7602023$. They change $S,U,D$ and avoid the original $a,v$ in both factor positions. The sole witness at $T=7602023$ is the displayed one. I also confirmed $(1021095,3,8,7,15629,17)$.

The first four offsets miss by direct comparison of divisors of $p(p+S)/4$ with their negatives modulo $S$. At $279$, divisors of $620020$ alone have no opposite pair. At $7602023$ I tested all products of two divisors of $1900506$ for the dual congruence. For the exchange at $(u,a)=(5,4276)$ I tested $b\mid279$, $c\mid38005839$ for $b\equiv pc\pmod{4ua}$. Both tests miss. The unrestricted dual row works since $9\mid6^2$ and $p+36=23\cdot107819$.

## Keeping 1069 even when changing rows

Here $4276=4\cdot1069$, with $1069$ prime and $J(1069,p)=-1$. As in [the prefix test](../Prefix.md), the row value $B$ must be divisible by $q$. Put $m=B/q$. A hit would give $R\mid m^2$ and $R\equiv-B\pmod t$ by taking $R=mu/v$ from $uv\mid m$, $t\mid u+qv$. I checked this necessary condition directly on both progressions. This also provides a smaller independent check that no earlier reciprocal witness retains $q$ in its pair. The stronger assertion about the entire window, including any unused factor of $B$, follows from the full enumeration above.

```python
from sympy import isprime, factorint

p, q, T = 2479801, 1069, 7602023
assert isprime(p) and isprime(q) and pow(q,p//2,p) == p-1
for reciprocal in (False, True):
    initial = pow(-p, -1, 4*q) if reciprocal else -p % (4*q)
    count = total = 0
    for t in range(initial, T if reciprocal else p, 4*q):
        B = (p*t+1 if reciprocal else p+t)//4
        assert B % q == 0
        ds = [1]
        for f, e in factorint(B//q).items():
            ds = [v*f**a for v in ds for a in range(2*e+1)]
        assert all((R+B) % t for R in ds)
        count += 1
        total += len(ds)
    print(initial, count, total)
```

The fixed progression starts at 279 and has 580 candidates, contributing 15,588 divisors. The reciprocal progression starts at 3571 and has 1,777 candidates below $T$, contributing 308,439 divisors. At $T$ the original witness has $1069\mid a$, so this is the first reciprocal index for that prime. These computations and the review deductions are outside Lean.

I checked [Dahan's character calculation](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3207-L3227), [Liu's divisor tests](https://doi.org/10.5281/zenodo.24885066), [Hughes's Lean shift analysis](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean#L401-L438) and [the finite search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). None of the counts here relies on their reported computations.
