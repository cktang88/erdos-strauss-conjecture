# Family 383 and prime factors exclusive to one row

[Local Lean proof](../ESC/Heights.lean) · [OpenAI family 383 scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md) · [Paired rows](OpenAITransfer.md) · [Finite-window obstruction](FreshBarrier.md)

The new application of effective abc is a **simultaneous rank bound across a growing list of rows**. Truncated Vojta additionally gives independence of square classes for most members of a fixed list. Both concern multiplicative relations in the rationals. Failure of the Erdős–Straus tests is an additive condition on divisors modulo the offset. A specific limitation of transferring between these is given below.

## Effective abc and growing lists

For $T\ge3$ list the $n$ functions $F_i(p)=a_i p+b_i$ given by both $p+t$ and $pt+1$ for every $3\le t\le T$ with $t\equiv3\pmod4$. We use the numerators to avoid divisions. Let $S\ge1$ encode excluded primes, including 2 to pass to $X_t,K_t$. Put
$$D_i=\prod_{j\ne i}|a_i b_j-a_j b_i|,\qquad
P_i=\prod_{r\mid F_i(p),\ r\nmid S,\ r\nmid F_j(p)\ (j\ne i)}r,$$
where $r$ runs over primes. The determinants are nonzero since the roots are distinct. Each prime of $F_i(p)$ divides $S D_i P_i$ by elimination of $p$.

**Lean implication.** Assume the positive-constant inequality `Bound ε C` in [Heights](../ESC/Heights.lean). The [explicit inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60) would give this input at any $\varepsilon>0$. Its [cutoff](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean#L16-L30) is $C=3^{2^{d^3}}$ with $d=2^{w^{50}}$, $w=2^{\lceil64000/\eta_0\rceil}$ and $\eta_0=\varepsilon/(1+2\varepsilon)$. The multiplier is explicit but impractical. No numeral of that size is evaluated locally.

Take $D=|a_i b_j-a_j b_i|>0$. Order the indices so that $U=a_jF_i(p)$ and $V=a_iF_j(p)$ satisfy $U+D=V$. If every prime of $UV$ divides $N$, divide this sum by $g=\gcd(U,D)$. The primitive triple has radical at most $DN$ by prime-set inclusion. Hence $V\le DC(DN)^{1+\varepsilon}$, since $g\le D$. The contrapositive is `escape`. Its version `affine` excludes the slopes as well, leaving a genuine new prime in one of the two form values.

**Paper consequence.** With $N=a_i a_j S D_i D_j P_i P_j$ this gives, for every pair,
$$p\le C T^2 (T^{4n} S P_i P_j)^{1+\varepsilon}.$$
Indeed $D\le T^2$, $a_i a_j\le T^2$, and $D_i,D_j\le T^{2(n-1)}$. It is essential here that $S$ occurs just once.

Fix $0<\eta\le1$, take $\varepsilon=\eta/8$ and assume $S\le p^{1-\eta}$. For all sufficiently large $p$, uniformly for
$$3\le T\le\frac{\eta\log p}{64\log\log p},$$
**all but at most one** $P_i$ exceed $p^{\eta/4}$. Otherwise the expression inside parentheses is at most $p^{1-7\eta/16}$ since $n\le T$ and $\log T\le\log\log p$. Raising to $1+\eta/8$ still saves a fixed power of $p$ against $CT^2$. The pair inequality is a finite sufficient threshold even without this asymptotic simplification.

A prime exclusive to one row detects its exponent in any multiplicative relation by taking valuations. Thus the rank modulo rational $S$-units is at least $n-1$. With $S=2$ the actual $X_t,K_t$ are multiplicatively independent in $\mathbb Q^\times$ for large $p\equiv1\pmod4$. The exclusive primes annihilate all but at most one exponent, and the last row is greater than one. This does not require $p$ prime. The rank statements and asymptotics are deductions on paper.

## Vojta and square classes

Now fix the affine list and $S$. On $\mathbb P^1/\mathbb Q$ take the reduced divisor consisting of the $n$ roots and infinity. Its log canonical bundle has degree $n-1$. The boundary is normal crossings, the points $[p:1]$ have degree one and discriminant term zero, and the big bundle can be $\mathcal O(1)$. Enlarge the fixed excluded primes by the slopes and determinants. Away from these, meeting the boundary on reduction is exactly divisibility of one row, counted once. Contributions at the finitely many excluded primes are bounded since the count is truncated.

Under [truncated Vojta](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L45-L63), the proper exceptional closed set on this curve is finite. Thus for large integer inputs the product of the remaining prime supports $R_i$ is $\gg p^{n-1-\varepsilon}$. Let $E_i$ be the product of those same primes of valuation **exactly one**. Since $R_i^2\le F_i(p) E_i$,
$$\prod_i E_i\gg p^{n-2-2\varepsilon}.$$
For $0<\varepsilon<1/2$, at most two rows can have $E_i=1$, because each is $O(p)$. This gives at least $n-2$ independent classes even modulo squares and the prescribed units. The specialization is on paper and has no asserted uniform threshold as $T$ varies.

The [effective solver](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean#L368-L395) works on finite encodings and returns an exceptional set. No encoding or execution of it was done here. [Strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L97-L119) concerns the indicated good locus and, with boundary, integral sections over a **fixed** finitely generated ring. Our input points generally meet the boundary at new primes, so that finiteness result does not remove them. [Sharp higher abc](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) permits exceptional hypersurfaces beyond triples. Computing [exceptional curves for four terms](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/MinimalFourTermException.lean#L321-L379) concerns a height inequality. It does not classify four-term unit-fraction identities.

## Test against the proposed transfer

The [Zilber–Pink declarations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L939-L978) require a mixed Shimura realization and fixed projective immersion for a degree bound, with a connected canonical model and algebraic immersion for listing optimal subvarieties. Even granting the torus interpretation, a congruence in a finite unit group need not give a rational multiplicative relation.

There is an explicit obstruction. Take the selected $2B$ offsets from [FreshBarrier](FreshBarrier.md). The $4B$ row values each contain their own squarefree cofactor greater than one and coprime to all other rows, for sufficiently large $p$. This follows directly from the distinct roots and roughness in that construction. Picking a prime of each cofactor makes **all $4B$ square classes independent**, even modulo any fixed list of excluded primes for large enough $p$. Yet every selected opposite-pair test misses. This last example uses the paper sieve and neither abc nor Vojta. It rules out an inference from maximal global rank alone. The remaining target needs information on the *reduced residues of the private factors*.

## Revision checks

[OpenAI PR 8](https://github.com/openai/math/pull/8) was at merge `0a7d702` in the December 12 Chicago scan. I inspected the challenge signatures and linked solution files, without building that external library. The local Lean 4.36.0 proof uses only its displayed bound hypothesis. Other comparisons included [Alpöge's effective Mordell work](https://alpo.ge/papers/conditional%20algorithmic%20mordell.pdf), [Dahan](https://arxiv.org/abs/2611.08717), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [the Lean optimality project](https://github.com/Adeel-19U/erdos-straus-lean/tree/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e), [Pasky's AI archive](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a) and [the notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). None was used as an axiom.
