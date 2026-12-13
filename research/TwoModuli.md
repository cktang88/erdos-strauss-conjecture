# An obstruction even when the moduli can differ

[Lean](../ESC/TwoModuli.lean) · [Finite sample](../scripts/two_moduli.py) · [Common modulus](RootLimit.md)

Fix $C>0$ and $0\le\delta<1/6$. **On paper, a set of positive lower relative density among primes in each of the two target classes has no lift at any prime $\ell>11$ dividing $p^2+44$, even allowing all $m\le C\ell^\delta$ and either root.** The target classes here are the Mordell classes with $p\equiv1\pmod5$ and $p\equiv2$ or $6\pmod{11}$. This does not impose the early offset failures, Core or a norm miss. It rules out covering those initial progressions by this mechanism alone. Neither the unrestricted Type II test nor the conjecture follows from a failed lift.

## What changes if the cofactors differ

Write $4h=m\ell+1$, $4k=n\ell+1$ and take $r\mid h^2$, $s\mid k^2$. The two residues are opposite roots if $\ell\mid r+s$ and $16rs\equiv44\pmod\ell$. For $\ell$ prime dividing $p^2+44$, the product $(p+4r)(p+4s)$ vanishes modulo $\ell$. With $m,n$ both coprime to $\ell$, it suffices that $m\mid p+4r$ and $n\mid p+4s$ at this same input. Lean theorem `lift_pair` transfers to the checked Type II cutoff for primes $p\equiv1\pmod{12}$. Theorem `gcd_dvd` gives $\gcd(h,k)\mid m-n$ from $m-n=4mk-4nh$.

## Counting possible prime labels in Lean

Ignore both cofactor lifts and require just one $r\mid h^2$ with $\ell\mid(4r)^2+44$. Reducing $r/h=a/b$ gives $h=abd$, $r=a^2d$ with $a,b,d>0$. Indeed $a$ divides $\gcd(r,h)$ since $r\mid h^2$. As $4h\equiv1\pmod\ell$, we have $4rb\equiv a\pmod\ell$, so
$$
\ell\mid a^2+44b^2,\qquad
\ell\mid16a^4d^2+44,\qquad
\ell\mid704b^4d^2+1.
$$
The last follows by multiplying the first form by $(4bd)^2$. Thus $45\max(a,b)^2\ge\ell$. For $i=\min(a,b)$, `encode` gives
$$16(id)^2\le45(m+1)^2\ell,\qquad
\ell\mid16i^4d^2+44\quad\text{or}\quad\ell\mid704i^4d^2+1.$$

For $X\le\ell\le2X$, $m\le M$, choose $B$ with $90(M+1)^2X\le16B^2$ and $704B^4+44<X^5$. Each pair $id\le B$ supplies at most four prime factors $\ge X$ from each form. Theorem `count` bounds the number of distinct labels by
$$8\sum_{i=1}^B\lfloor B/i\rfloor.$$
The same pair list works for every $m$ simultaneously. All four public results have only standard axioms in Lean 4.36.

On paper take $B=\lceil3(M+1)\sqrt X\rceil$. For $M\le\sqrt X$ and $X$ sufficiently large, this gives $O((M+1)\sqrt X\log X)$ labels. In particular define $L$ to be the primes $\ell>11$ satisfying this single-root condition for any $m\le C\ell^\delta$. For $\alpha=1/2+\delta$ we have $|L\cap[X,2X]|\ll_C X^\alpha\log X$ and $\sum_{\ell\in L}1/\ell<\infty$.

## Passing from labels to the actual inputs, on paper

Assume $\ell\mid p^2+44$ and $\ell\mid p+\varepsilon4r$ for $\varepsilon=\pm1$. Set $w=(p^2+44)/\ell$. We first prove $\ell\ll_C p^{3/2}$.

For sufficiently large $\ell$, both $a<\ell/2$ and $44b<\ell/2$. Otherwise $a\ge\ell/2$ implies $bd\le m$, hence $\ell\le704m^4+1$. Similarly $b\ge\ell/88$ implies $ad\le44m$, hence $\ell\le16(44m)^4+44$. Both contradict $m\le C\ell^\delta$ for large $\ell$ since $4\delta<1$.

Define
$$U=(pb+\varepsilon a)/\ell,\qquad V=(pa-44\varepsilon b)/\ell.$$
Both are integers by $pb\equiv-\varepsilon a$ and $p^2\equiv-44\pmod\ell$. They are nonnegative since each numerator exceeds $-\ell$. The positive correction in one numerator is less than $\ell/2$, so that quotient is at most twice the uncorrected quotient, even if zero. The other correction is negative. Hence $dUV\le2abd p^2/\ell^2\le mw$. Now
$$wa=pV+44\varepsilon U,\qquad wb=pU-\varepsilon V.$$
Multiply these equalities and use $4abd=m\ell+1$. Reducing modulo $p$ gives
$$p\mid176dUV+44mw+w^2,\qquad p\le220mw+w^2.$$
If $w<\sqrt{p/2}$, then $m\ll_C p^{2\delta}$ since $\ell\le p^2+44$, and $220mw=o(p)$. This contradicts the last inequality for large $p$. Therefore $w\gg\sqrt p$, proving the asserted height bound.

For $P<p\le2P$, the labels $\sqrt P<\ell\ll_C P^{3/2}$ each give at most $O(P/\ell+1)$ inputs even among integers, since the polynomial has two roots at most. Summing over dyadic blocks costs
$$
O_C\big((P^{(1+\alpha)/2}+P^{3\alpha/2})\log P\big)=o(P/\log P)
$$
since $\alpha<2/3$.

Fix a reduced progression modulo 9240 in either target class. Extend it by CRT to one reduced class modulo $Q$, avoiding $p^2+44\equiv0\pmod\ell$ for every prime $11<\ell\le Y$. Here $Y$ is large but fixed. For $Y<\ell\le\sqrt P$ each root gives at most one reduced class modulo $Q\ell$. [Brun–Titchmarsh](https://doi.org/10.1112/S0025579300004708) bounds their aggregate contribution by
$$
\ll \frac{P}{\varphi(Q)\log P}\sum_{\ell\in L,\ \ell>Y}\frac1{\ell-1}
$$
with an absolute implicit constant once $P$ is sufficiently large in terms of $Q$, since $Q\ell\le P^{3/4}$. Choose $Y$ so that this bound is less than half the main term for the fixed progression. The prime number theorem in progressions and the larger-label estimate leave a positive proportion. This argument only uses the same-prime root condition and works without the auxiliary congruence modulo $m$.

## Test on harder inputs

Run `python3 scripts/two_moduli.py` with SymPy. Of the [341 norm misses through offset 23](ElevenRescue.md), the following counts refer to inputs with at least one qualifying prime factor above 11. Actual and opposite each impose the lift at the cofactor, with residues $p$ and $-p$ respectively at $\ell$. A pair requires both signs at the same $\ell$.

| Allowed $m,n$ | Actual | Opposite | Common modulus | Different moduli |
|---|---:|---:|---:|---:|
| Divisors of 165 | 12 | 12 | 6 | 0 |
| Divisors of 1155 | 18 | 16 | 9 | 0 |
| Divisors of 3465 | 19 | 17 | 9 | 0 |

No larger fixed menu can resolve the initial progressions. To revisit this approach, require stronger information from simultaneous failure of the other tests or a construction with substantially larger cofactors.

I checked [Adeel's latest audit update](https://github.com/Adeel-19U/erdos-straus-lean/commit/b6dec06efb3d9dbc717c395482b2ac55ae369ae1), [Dahan's two affine forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3188-L3254), [Pasky's z92](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Wang's AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), the [notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420), arXiv and OpenAlex. [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) was still first in the exact ASCII arXiv update query. These were source checks. The finite arithmetic and paper argument above do not assume external formalizations.
