# An exact short test for both orientations

[ReflectMark.lean](../ESC/ReflectMark.lean) formalizes the involution in the [common row computation](../scripts/square_row.py). All 22 theorems use only standard Lean axioms.

## Existence when the prime may vary

Write $p=4M+1$. By **ReflectMark.conjecture_iff**, the full conjecture is equivalent to asking at every prime $p$ in the Mordell classes for
$$
q\text{ prime},\quad J(q,p)=-1,\quad p+s=4qW,\quad 0<s<p,\quad r\mid W^2
$$
with at least one of
$$
s\mid4q^2r+p,\qquad s\mid4qr+1.
$$

**Both branches are short.** Compared with [SquareRow](SquareRow.md) the reflected branch uses one copy and may change $q$. The existence assertion remains open.

Put $j=(s+1)/4$ and $X=M+j=qW$. Then $s$ is coprime to $4qW$ because $p$ is prime and $0<s<p$. The tests become
$$
s\mid W+qr\qquad\text{or}\qquad s\mid j+qr.
$$
Thus one may hold $qr$ fixed and vary only the target. Equivalently, writing $E=W^2/r$, multiplication and cancellation give $s\mid p+4E$ or $s\mid p^2+4qE$, respectively. Indeed $E$ is a unit modulo $s$, and $4qW\equiv p\bmod s$. These last rewrites are on paper.

## Involution

For every $j>0$ let $s=4j-1$. A mark has $\rho\mid X^2$ and $s\mid j+\rho$. The [decoder](../ESC/ResidualMark.lean) and **Pair.read** give canonical coordinates
$$
a=\rho/\gcd(\rho,X),\quad d=\rho/a^2,\quad u=X/(ad),\quad
m=(4\rho+1)/s,\quad v=um-a.
$$
They satisfy $pm+1=4dva$, $a+v=um$, $m\equiv3\bmod4$ and $\gcd(a,u)=1$. Conversely any such pair recovers a mark at $j=uad-M>0$ with $\rho=a^2d$. The theorem **Pair.div_injective** uses [uniqueness of the label](UniqueMark.md) and explicit readback to show that even the divisor alone determines all the coordinates at fixed $M$.

Since $\gcd(v,u)=1$, swapping $a,v$ gives an involution on the marks with $u,d,m$ fixed. Also $\gcd(a,v)=1$ since $a$ is coprime to $m$ and $a+v=um$. Equality would force $a=v=1$ and then $m\mid2$, impossible. From $sm=4a^2d+1$ and $pm+1=4dav$ we get $s<p$ exactly when $a<v$. Consequently **exactly one** member of each pair of marks is short.

## Prescribed prime and exponent

Fix any prime $q$. The reflected condition at exponent $e$ means $X=qW$, $\rho=q^e r$ and $r\mid W^2$ at some mark, possibly long. No sign or primality assumption on $p$ is needed below. In **short_iff**, enumerate only $1\le j\le M$ and the marked divisors $\rho$ on that row.

| Exponent allowed | Exact condition on the short representative |
|---|---|
| 1 | $q\mid d$ |
| 2 | $q\mid a$ or $q\mid v$ or $q^2\mid d$ |
| Either | $q\mid a d v$, equivalently $q\mid(pm+1)/4$ |

For exponent 1, $q\mid\rho=a^2d$ and $q\mid X^2/\rho=u^2d$. The coprimality of $a,u$ forces $q\mid d$, which conversely works in both orientations. For exponent 2 the oriented test is $q^2\mid a^2d$, equivalent to $q\mid a$ or $q^2\mid d$. Including the other orientation adds $q\mid v$.

**reciprocal_iff** proves the last test in terms of [Unitary.Opposite](../ESC/Unitary.lean). It suffices to find $m$ with any opposite pair and $q\mid(pm+1)/4$. One need not impose that $q$ divides either member. Conversely any reflected hit in either exponent supplies such an $m$. For odd $q$ this restricts $m$ to $pm\equiv-1\bmod q$.

**supply** proves the existence implication used at the top. Given any pair, choose its short orientation. Then $4d\mid p+s$ and $sm=4a^2d+1$, so [typeI_sign](../ESC/Remaining.lean) gives $J(d,p)=-1$. A negative prime factor of $d$ always exists, furnishing the one-copy witness. The prime supplied this way need not be a prime chosen in advance. **Reflected.solve** proves sufficiency for either exponent through the attained [minimum](Minimum.md).

## Independent finite check and comparisons

At $p=2521$ the negative primes available in exponent 1 are $11,19,29,47,53,163$. In exponent 2 they are $17,29,43,47,53,163$, agreeing with the earlier script. I computed these by direct short divisor enumeration and checked their union against the factors of $(pm+1)/4$ on every mark. At $j=118$, $\rho=3179$, $(a,v,d,u,m)=(17,91,11,4,27)$, so $11$ works with one copy. This computation is outside Lean.

The refresh included [Hughes's fixed-shift involution](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean), [Pasky's Vieta analysis](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/bsA_fricke_vieta.md), [Adeel's nonresidue witnesses](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d2fe44b53c12ea873405bd09d04607cc163ca8a/optimality/Xi5/NonResWitness.lean), [the solver notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_colab_gpu_sieve.ipynb), [OpenAI/math PR 8](https://github.com/openai/math/pull/8), [withdrawn arXiv 2609.09204](https://arxiv.org/abs/2609.09204) and [arXiv 2611.14167](https://arxiv.org/abs/2611.14167). Hughes uses negation on units for a sieve. Here the involution acts on integer marks and preserves the reciprocal modulus. The proof builds on [the earlier local review](reviews/SquareRow.md).
