# Two targets in the last principal-unit digit

[Current construction](NormRotation.md) · [Single base](JointRow.md) · [Earlier lift at 3](Schanuel.md)

**Decision.** Keep the finite translation by units near 1. It yields an unconditional sufficient test on paper, including one case where the complementary divisor is needed at that row. The transcendence and rank assertions below are external and unused in this deduction.

## What the December 12 components supply

* [Complex Schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L11-L15) would make $1,1/\log f_1,\ldots,1/\log f_n$ rationally independent for distinct primes $f_i$. Indeed the logs are rationally independent by factorization, their exponentials algebraic, and clearing denominators gives a polynomial with distinct monomials. Kronecker then aligns the fractional parts of $m/\log f_i$ in arbitrary open intervals for arbitrarily large integers $m$. [Guillabert's new Lean application to variants of Erdős 291](https://github.com/max-otc/crx-erdos-291/tree/6b362f613c23f43f5859dd01562fc709292bc1a4) uses this kind of freedom. Here $p/(4q)<W<p/(2q)$ and the prime powers must divide the same $W$. A dense orbit with no prescribed return time does not give this. The [translation action on polynomials](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L950-L970) suggests comparing both targets under one set of translations.
* [The local exponential disk](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L216-L238) requires valuation strictly above $1/(\ell-1)$. Our quotient below lies in $1+\ell\mathbb Z_\ell$ for odd $\ell$. We retain the entire base residue separately. The [Lean rational-rank and differential conclusions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L246-L258) describe unrestricted linear relations. For the last digit, the elementary product calculation below suffices.
* [Leopoldt and Gross–Kuz’min](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L361-L388) specialize in the rotation field $\mathbb Q(\sqrt{-5})$ to ordinary unit rank zero and local norm-log rank one at a split prime, zero at an inert or ramified prime. In the split case the span is over $\mathbb Q_\ell$, with no restriction on valuations of coefficients or support in $W$. The [kernel lemma](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L950-L978) explains why the residue must be retained. The [quantitative measure](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L30-L38) fixes the tuple before its constants. Even a nonzero logarithm can have zero first digit.

## Last-digit criterion

Take $p+s=4qW$, $0<s<p$ with $p$ a Mordell prime, $q$ a prime nonresidue. Let $s=\ell S$ for a prime $\ell\ge5$ dividing $S$. Write $R(B)$ for the ratios of two divisors of $B$, evaluated modulo $s$, whenever $B\mid W$. All denominators are units.

Put $n=(\ell-3)/2$. Allocate $B\prod_{i=1}^n F_i\mid W$. Choose **two potentially different** bases $x,y\in R(B)$ with $x\equiv-q$, $y\equiv-p\bmod S$. For each $i$ choose $z_i\in R(F_i)$ with $z_i\equiv1\bmod S$ but $z_i\not\equiv1\bmod s$. Define digits in $\mathbb F_\ell$ by
$$
(-q)/x=1+Sc,\qquad (-p)/y=1+Sc',\qquad z_i=1+S\delta_i\pmod s.
$$
This notation means equality modulo $s$ in all three expressions. Since $s\mid S^2$, multiplication adds digits and inversion negates them. The spare factors realize all translations by
$$D=\sum_i\{0,\delta_i,-\delta_i\}.$$
Indeed both the numerator and denominator products fit separately into $W$. Common factors between the allocated integers are allowed if their multiplicities fit.

The direct target $-q\in R(W)$ gives opposite divisors of $qW$, hence a Type II solution. The reflected target $-p\in R(W)$ gives the requested one-copy test. In fact for $a/b=-p\bmod s$, put $r=Wb/a$. Then $r\mid W^2$ and $4qr\equiv p b/a\equiv-1\bmod s$.

**Assume the direct target misses.** Then $c\notin D$. A reflected hit is forced if $c'\ne\pm c$. More precisely, a failure of both translated tests requires all $\delta_i=\pm\delta_1$ and
$$
c,c'\in\{\pm(\ell-1)\delta_1/2\}.
$$
The displayed exceptional conditions together are also sufficient for both *restricted* tests to miss.

For the proof, Cauchy–Davenport gives $\#D\ge1+2n=\ell-2$. Its complement is symmetric and avoids zero, so it consists of $\pm c$ if the direct target misses. Moreover, if two directions $d,e$ differ up to sign, their two summands already give at least seven values. Beyond $0,\pm d,\pm e$ at least one of $d+e,d-e$ supplies a new pair. Otherwise $e/d$ would lie both in $\{-2,-1/2\}$ and in $\{2,1/2\}$, impossible for $\ell\ge7$. At $\ell=5$ there is just one direction. Adding the remaining summands now gives every digit. For coincident directions $D=[-n,n]\delta_1$ directly. This also explains the sharpness for arbitrary digit data. One fewer aligned direction leaves four missing digits, allowing two unrelated opposite pairs.

This is a finite implementation of translation, with a loss of one factor relative to filling **every** digit by the elementary sumset bound. Neither a common projected base nor a discrete logarithm on the full unit group is necessary.

## Two controls

* At $p=4771321$, $E=19$, $U=1223957$ give $U^2+5E^2=313974p$ and $U-2E=5121\cdot239$. Take $q=239$, $s=75$, $S=15$, $W=161\cdot31$. Use $x=1$, $y=7/23$, $z_1=31$. The digits $(c,c',\delta_1)=(4,2,2)$ give $y z_1=-p\bmod75$. Thus $r=529$ and $(4qr+1)/s=6743$.
* At $p=100962649$, choose the least nonresidue $q=11$, $s=147$, $S=21$, $W=1241\cdot43^2$. Use $x=73$, $y=17$, $z_1=z_2=43$. The digits $(1,5,2,2)$ give $y/z_1=-p\bmod147$. Here $r=5804011>W$, with complementary divisor $W^2/r=907171$.

In each case $-p\notin R(B)$ and $-1\notin R(qW)$, so the direct divisor-pair test misses even on all of $qW$. A reflected ratio $a/b\equiv-p$ itself gives an opposite pair $a,pb$ among divisors of $pqW$. The exclusion here concerns divisors of $qW$ only. Both inputs have QuickII hits elsewhere, at indices 4 and 2 respectively. The following integer checks are outside Lean.

~~~python
from sympy import divisors, isprime, legendre_symbol
for p,q,s,B,f,n,r in [(4771321,239,75,161,31,1,529),
                      (100962649,11,147,1241,43,2,5804011)]:
    W = B*f**n
    def R(m):
        d = divisors(m)
        return {a*pow(b,-1,s)%s for a in d for b in d}
    assert isprime(p) and isprime(q) and legendre_symbol(q,p) == -1
    assert p+s == 4*q*W and (W*W)%r == (4*q*r+1)%s == 0
    assert s-1 not in R(q*W) and -p%s not in R(B) and -p%s in R(W)
~~~

**Stop condition.** For a general input we still need a square factor of $s$, suitable base ratios and disjointly budgeted factors. The controls construct rows with this data and do not supply them for prescribed $p$. At squarefree $s$ this criterion is unavailable.

The December 13 refresh also checked the [external complex build report](https://github.com/carlok/openai-schanuel-build-check/tree/173cc6dcbe62c13e4202412795857f39599769fc), [p-adic log products](https://github.com/telaviv/p-adic-log-products/tree/9e4570067a2140f7193e3befee3bf0f1335419d8), [Adeel's latest commit](https://github.com/Adeel-19U/erdos-straus-lean/commit/2262b40fa6d9f7d8e18a941099fba6ddb89e4590) on Problem 7, [the solver notebook repository](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and arXiv listings including [regulators](https://arxiv.org/abs/2611.41051v1) and [the exceptional set](https://arxiv.org/abs/2611.14167v2). The OpenAlex and general web queries were rate-limited. No external modules were built or imported here.
