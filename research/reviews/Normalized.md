# Review of the two normalization obstructions

December 12, 2026 UTC. I reproduced both examples in
[Normalized.md](../Normalized.md) and reran [Inverse.lean](../../ESC/Inverse.lean)
with Lean 4.36.0. **Both exclusions hold for ordered coordinates.**
The examples are computational checks. Neither prime is a counterexample
to the existence of a zero-lift witness.

## Algebra

When \(h\mid\gcd(a,u)\), replacing \((g,a,u)\) by
\((hg,a/h,u/h)\) preserves both products and \(a/h\mid hg\).
The size bound uses \(s<p\), since \(4hg\le p+s\).
A replacement preserving the two factors in order must have
\(G\mid\gcd(gu,ga)=g\gcd(u,a)\). Thus taking the full gcd attains
the maximum allowed by these identities. At \(p=9666001\) this gives
\(G=2197\) with \(799\cdot11=4G+1\) and \(p+799=4G\cdot1100\).

For the first obstruction \(a-c=37-6=31=r\) lifts the second coordinate.
For the second \(a-c=13-2=11=t\) lifts the first. Both have
\(\gcd(a,u)=1\), \(22c<g\) and \(11a\le g\). Here \(c\nmid g\).
The necessary conditions for keeping the first or second coordinate follow
respectively from \(p+R\equiv0\) and \(pT+1\equiv0\) modulo \(4G\).
After the size restrictions these leave the following numbers of
candidate moduli.

| Prime | Fixed first coordinate | Fixed second coordinate |
|---:|---|---|
| 1564921 | 14 at 31 | 26 at 487 and 6 at 3003 |
| 6441481 | 6 at 123 and 15 at 799 | 9 at 11 |

The embedded Python passed. I separately checked the early misses by
forming the residues of all divisors of \(p(p+q)/4\) modulo each
\(q=3,7,11,15\). None of the eight sets contains opposite residues.

## Independent enumeration

I scanned the entire allowed range, without taking inverses or first
filtering moduli by the fixed-coordinate restrictions. Iterate through
positive \(C\), then through all multiples \(G\) of \(C\) with \(2G<p\).
Set \(R=4G-(p\bmod 4G)\), positive and below \(4G\) since \(p\)
is an odd prime. Retain exactly the cases where \(R\mid4GC+1\) and
\(T=(4GC+1)/R<4G\). All products fit in signed 64-bit arithmetic.
For each fixed \(G\), the inverse of \(R\) is unique in this interval,
so each successful modulus is counted once.

| Prime | Pairs \((C,G)\) tested | Successful moduli | Least successful \((G,R,T,C)\) | Hits keeping \(R\in\{r,s\}\) or \(T\in\{t,e\}\) |
|---:|---:|---:|---|---:|
| 1564921 | 10,739,030 | 103 | (264,71,119,8) | 0 |
| 6441481 | 48,760,618 | 167 | (17,23,3,1) | 0 |

The order matters. For the first prime \((G,R,T,C)=(2038,263,31,1)\)
reuses 31 in the second position. This is the only exchange of positions
among all hits in the two examples. A claim that the original numbers
must disappear entirely would therefore fail.

I refreshed arXiv, OpenAlex and GitHub searches for modular inversion
and the Lean and notebook projects. [Modular inversion in Mordell classes](https://arxiv.org/abs/2610.41027v1)
concerns strict Grid certificates and frequencies in inversion orbits
modulo 840. [Hughes's Lean branches](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean)
and the [finite offset notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb)
also concern different searches. I found no result there ensuring that
normalization at a new modulus preserves a coordinate.
