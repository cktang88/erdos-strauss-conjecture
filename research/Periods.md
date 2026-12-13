# Quantitative separation of linked offsets

[Lean proof](../ESC/Periods.lean) · [Prime cutoff](../ESC/PrimeBound.lean) · [Sharpness of 44](reviews/PrimeBound.md)

For a [primitive hit](Unitary.md) at $t\ge19$, put $K=(pt+1)/4=dav$, $a<v$ and $ts=4da^2+1$. **Every prime $r\mid K$ satisfies**
$$
44(t+3)r^2<tp^2.
$$
**For $p\equiv1\pmod8$ and $t\ge44$ one has $44(t+7)r^2<tp^2$.** Both results are unconditional Lean theorems. They preserve the limiting constant 44. For a progression $T=t_0+4qj$, $pt_0+1=4qm$, $m+pj=rh$, `cofactor` gives $44(T+3)j^2<Th^2$ at a hit with $T\ge19$.

The subsequent [Seven proof](../ESC/Seven.lean) gives $44(t+8)r^2<tp^2$ for all six Mordell classes at $t\ge19$. The constant 8 is sharp on those hypotheses. The [review](reviews/Seven.md) strengthens it further under earlier offset exclusions, on paper. [Frontier](../ESC/Frontier.lean) incorporates 8 into the full equivalence.

## The gap calculation

If $t+w+1\le s$ and $w\le t$, then
$$
4d(t+w)v^2=\frac{(pt+1)^2(t+w)}{ts-1}<tp^2.
$$
Indeed $3t<p$ gives $(pt+1)^2<(t^2+1)p^2$, and $2t+w\le t^2$ gives $(t^2+1)(t+w)\le t(ts-1)$. Both offsets are 3 modulo 4, permitting $w=3$. A factor of $d$ obeys the stronger $50d<7p$. For $a\ge4$ use $2ad<p$, and otherwise use $v\ge t-a$ since $t\mid a+v$. The worst case $a=2$ gives $(56-50)td\le112d+7$ if $7p\le50d$, impossible as $t\ge19$ and $d\ge11$.

For the extra gain at $t\ge44$, the multiplier estimate suffices for primes dividing $d$ and $22a<p$ handles factors of $a$. For $r\mid v$ use $w=7$ if $s\ge t+8$. At $s=t+4$, $d\ge12$ already suffices using $w=3$. For $d=11$ one has $(t+2)^2=44a^2+5$. Reduction modulo 16 forces $a$ odd and $t\equiv7\pmod8$. Thus $44av=pt+1\equiv0\pmod8$ forces $v$ even. Now $v\ge4$ and $2r\le v$.

Two finite controls from the six Mordell classes pass the four early filters. At $p=1201,t=31$, $K=2^2\cdot13\cdot179$ passes the old prime cutoff but fails the first improvement. At $p=38329,t=275$, $K=3^3\cdot17\cdot5741$ passes the $+3$ test but fails the $+7$ test. Neither row has a divisor equal to $-1$ modulo $t$. These exclusions concern a primitive hit at that offset. Excluding arbitrary opposite divisors via this argument also needs the hypotheses of [Unitary.iff_divisors](../ESC/Unitary.lean).

## Conditional transfer for a fixed prime support

The [integer subspace theorem with curve-period coefficients](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L186-L202) gives a further **paper-only** consequence. Fix a nonempty finite set $S$ of $b$ primes and $\epsilon>0$. If all prime factors of $st$ are in $S$, then every prime $r\mid K$ satisfies
$$
1-44r^2/p^2\gg_{S,\epsilon}(\log p)^{-(b-1+\epsilon)}.
$$

For distinct primes $q_i\in S$, $L(z)=\sum z_i\log q_i$ has rationally independent coefficients by unique factorization. They lie in the specified field by integrating $dx/x$ from 1 to $q_i$ on the multiplicative group. The cited theorem, with no finite places, gives $|L(z)|\gg_{S,\epsilon}\|z\|_\infty^{-(b-1+\epsilon)}$ for nonzero integer vectors. In detail, complete $L$ by $b-1$ coordinate forms. Vectors violating the estimate with constant 1 have product of the forms at most $\|z\|_\infty^{-\epsilon}$, hence lie in finitely many proper rational subspaces. On each, use an integral basis of its integer lattice and repeat in lower dimension. Independence persists, the norms are comparable and the exponent improves. Dimension one is immediate.

Apply this to $z_i=v_{q_i}(s)-v_{q_i}(t)$. Both offsets are below $p$, since $(p-s)t=4da(v-a)-2>0$. Thus $\|z\|_\infty\ll\log p$, and $\log(s/t)\le(s-t)/t$. Use $w=\min(t,s-t-1)$ in `gap`, observing $s-t\ge4$, and use $50d<7p$ for the multiplier. This proves the claim. The inputs $S,\epsilon$ precede the implied constant. Even for $b=2$, allowing $S$ to vary destroys the underlying spacing estimate: consecutive primes with ratio tending to 1 have exponent differences $(1,-1)$. No restriction to fixed prime support follows from the search.

## What the other results in family 382 provide

I inspected the [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) and solution sources. I did not run the external proofs.

* [Sharp approximation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L60-L108) gives irrationality exponent 2 in the real curve-period field and exponents $-d$ for polynomial values and $-1/d$ for simultaneous errors of powers at a fixed transcendental input. The thresholds depend on the input, degree and accuracy. The proof above uses its subspace companion for a linear form in several logarithms. It needs no Schanuel hypothesis in addition.
* [Complex Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L12-L15) and the [odd-zeta and Hoffman results](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13-L26) supply independence statements. Independence alone permits arbitrarily good rational approximations and does not give the required spacing estimate.
* [The p-adic Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L246-L258) assumes the open exponential disk. [Logarithm measures, Leopoldt and Gross–Kuzmin](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L30-L73) concern a fixed independent tuple, regulator rank and a linear span of local norm logarithms. Vector-space spanning allows unrestricted coefficients. A divisor search requires bounded integer exponents. Even one nonzero 3-adic logarithm spans the one-dimensional space over the field while the divisors of 7 give only 1 and 7 modulo 9.

The December 13 UTC scan included [Egyptian fractions for few primes](https://arxiv.org/abs/2507.03727), [the exceptional-set update](https://arxiv.org/abs/2611.14167v2), [the Lean sieve project](https://github.com/Adeel-19U/erdos-straus-lean) and [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). None is used as an input. The new inequalities eliminate rows and do not force the existence of a hit.
