# Reducing a large reciprocal index

[Reciprocal branch](../ESC/Negative.lean) · [First denominator](CrossShift.md) · [Inverse lifts](Inverse.md)

For \(p\equiv1\pmod4\) prime consider a reciprocal witness
\[
 pt+1=4avd,\qquad a+v=ut
\]
in positive integers. The results here are mathematical deductions and
finite checks. Take \(a<v\) by symmetry. Equality would imply
\(t\mid2a\), impossible since \(t\equiv3\pmod4\) is coprime to \(a\).
Put \(x=adu\), \(s=4x-p\). Then
\[
 st=4a^2d+1,\qquad sv=ap+u,\qquad
 (p-s)t=4ad(v-a)-2>0.
\]
In particular \(0<s<p\), and \(s\equiv3\pmod4\).

## A descent and its exact condition

Let \(R=a^2d\), \(B=u^2d\), so \(RB=x^2\). For \(t\ge p\),
\(4R=st-1\ge sp-1>p+s=4x\). Thus \(B<x<R\).
Since \(4R\equiv-1\pmod s\), we have
\[
 -4B\equiv16RB=(p+s)^2\equiv p^2\pmod s.
\]
**Swapping \(a,u\) while keeping \(s,d\) works exactly when
\(s\mid p^2-1\)**. In that case take
\[
 t'=(4B+1)/s,\qquad v'=at'-u.
\]
Then \(sv'=pu+a>0\), \(pt'+1=4uv'd\) and \(u+v'=at'\).
In fact \(st'\le4x-3=p+s-3\), hence \(t'<p\). The coefficient
\(d\) is unchanged, so its negative character in the reciprocal test
persists. The identity \(4uv'd\equiv1\pmod p\) gives negative
character for \(uv'\), permitting a fresh negative prime extraction.

More generally, at fixed \(s\), a smaller index exists exactly when
some \(R'<R\) dividing \(x^2\) satisfies \(R'\equiv R\pmod s\).
The reconstruction below proves sufficiency. In particular any
\(c>1\) dividing \(R\) with \(c\equiv1\pmod s\) gives \(R'=R/c\).
If there is no such descent, the successive partial products of the
prime factors of \(R\), including 1, must have distinct unit residues.
This gives \(\Omega(R)<\varphi(s)\). Repetition would give
a nonempty product congruent to 1.

## A simultaneous obstruction to keeping coordinates

At the prime \(p=2479801\), take
\[
 (s,t,u,a,d,v)=(279,7602023,5,4276,29,38005839).
\]
Here \(t>3p\) and \(1069\mid a\) is a prime nonresidue. The prime
survives the first four offsets. The fixed Type II test at \(s\), the
dual test at \(t\) and the Type II linear test at \((u,a)\) all fail.

There are exactly **109** smaller-index witnesses in the orientation
\(a<v\), at 74 different first offsets and 65 different reciprocal
indices. None preserves **any** of the five coordinates \(s,u,a,d,v\),
even allowing either factor to replace \(a\) or \(v\). In fact
\(1069\nmid (pT+1)/4\) for every successful \(T<t\).
A smaller witness would therefore have to give up this negative prime
even as a factor of the entire window.

There are other solutions. For instance \((S,T,U,A,D,V)=
(1021095,3,8,7,15629,17)\) works, and the dual Type II row hits at
\(j=6,r=9\). This example obstructs preserving coordinates. It does
not refute descent with unrestricted changes, or an implication under
complete Type II failure.

## Exhaustion

For each \(0<S<p\), \(S\equiv3\pmod4\), take \(x=(p+S)/4\)
and each \(R\mid x^2\) such that \(ST=4R+1\) for some \(T<t\).
Set \(g=\gcd(R,x)\), \(a_0=R/g\), \(u_0=x/g\).
Coprimality gives \(a_0\mid g\), so \(d_0=g/a_0\) is integral.
All ways of writing \(R=A^2D\), \(x=AUD\) are
\[
 (A,U,D)=(ka_0,ku_0,d_0/k^2),\qquad k^2\mid d_0.
\]
Indeed \(A/U=R/x\). Conversely \(V=UT-A\) satisfies
\(SV=pA+U\), so \(V>A\) and \(pT+1=4AVD\). This also proves the
fixed-offset reconstruction used above. Every reciprocal witness
appears because the smaller factor selects \(0<S<p\).

I first enumerated the witnesses in C++ using a prime-factor sieve,
then repeated the count with the following Python using SymPy and
`PYTHONPATH=scripts`.

```python
from math import gcd, isqrt
from probe import early, divisors_of_square
from factor_pairs import offset
from sympy import divisors, isprime

p, s, t, u, a, d, v = 2479801, 279, 7602023, 5, 4276, 29, 38005839
assert isprime(p) and p%840 == 121 and not early(p) and not offset(p,4)
assert s+p == 4*a*d*u and s*t == 4*a*a*d+1 and a+v == u*t
assert p*t+1 == 4*a*v*d and pow(d,p//2,p) == pow(1069,p//2,p) == p-1
assert all((b+1)%(4*u*a) for b in divisors(a*p+u))
x0 = (p+s)//4
assert all((x0+r)%s for r in divisors_of_square(x0))
assert all((p+4*r)%t for r in divisors_of_square((t+1)//4))
rows = set()
for S in range(3,p,4):
    x = (p+S)//4
    for R in divisors_of_square(x):
        T, rem = divmod(4*R+1,S)
        if rem or T >= t:
            continue
        g = gcd(R,x)
        a0, u0 = R//g, x//g
        d0 = g//a0
        for k in range(1,isqrt(d0)+1):
            if d0%(k*k):
                continue
            A, U, D = k*a0, k*u0, d0//(k*k)
            V = T*U-A
            assert 0 < A < V and p*T+1 == 4*A*V*D and S+p == 4*U*A*D
            assert S != s and U != u and D != d and {A,V}.isdisjoint({a,v})
            assert (A*V*D)%1069
            rows.add((S,T,U,A,D,V))
print(len(rows),len({r[0] for r in rows}),len({r[1] for r in rows}))
```

## Related sources

I refreshed arXiv, DataCite and GitHub on December 12, 2026 UTC.
OpenAlex rate limited the query. I checked [Newton on divisor ratios](https://doi.org/10.5281/zenodo.23760689),
[Liu on prescribed denominators](https://doi.org/10.5281/zenodo.24885066),
[the cross-shift archive](https://github.com/linsen69/erdos-straus-cross-shift/tree/988ce4e1df43a880c86da108c748172ec165fb52),
[Hughes's Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984)
and [the finite search notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420).
The descent above is a special change at a prescribed denominator.
The [upper-index descent](Index.md) instead preserves the reciprocal
coordinate. Neither supplies a witness at an arbitrary input.
