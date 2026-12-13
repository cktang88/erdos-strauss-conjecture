# What family 384 supplies on a rotated row

[Current target](NormRotation.md) · [Two residue tests](../ESC/TwoResidues.lean) · [Older inverse rectangle](Dedekind.md)

**Conditional paper result.** Dirichlet GRH supplies small primes common to the rotation families of both primitive roots. It can even supply a prime offset sharing the same rotations and passing the two quadratic-residue checks. Almost all the offsets constructed below still fail both divisor tests. The obstruction counts rows for a prescribed prime $q$. It makes no assertion that all offsets fail, or that QuickII fails.

## Components checked

The [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026) remains at the PR 8 merge. I inspected these source interfaces without importing or rebuilding the upstream library.

* [FormalConjectures.lean, lines 176–190](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L176-L190) states the zero condition for primitive Dirichlet characters. This is the input used below, kept explicit as a hypothesis. The general number-field assertion is unnecessary.
* [Chebotarev.band](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Chebotarev.lean#L7-L30) works eventually in a fixed field and band. The [activation argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L6482-L6557) explicitly takes this order of limits. Here the field varies with $p$, and the offset must remain below $p$.
* [Selects, lines 15–39](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Select/Statement.lean#L15-L39) requires a nonzero residue strictly between the critical line and real part one. A missed divisor does not provide that pole. One cannot use this contradiction-stage excess as free positive mass under GRH.

## Joint prime supply at a fixed input

Fix a sufficiently large prime $p$ in any Mordell class and **any** prime nonresidue $E<p$. Take all the roots $0<U_i<p$ of $U_i^2\equiv-5E^2\bmod p$ coprime to $E$. There are one or two by [seed](../ESC/NormRotation.lean). Put $n_i=(U_i^2+5E^2)/p<6p$ and $D=p\prod_i n_i$.

Assume Dirichlet GRH. Let $X=B\log^2 p$ for a sufficiently large absolute constant $B$. Then at least $\gg X/\log X$ primes $q\in[X,4X]$ outside $2DE$ satisfy
$$q\equiv3\bmod4,\qquad (p/q)=(n_i/q)=-1\quad\text{for every }i.$$
For each of these $q$, put $A=4q$, fix $0<\epsilon<1/3$ and let $S=p^{2/3+\epsilon}$. At least $\gg S/(A\log S)$ primes $s\in[S,4S]$ outside $2DE$ satisfy
$$s\equiv-p\bmod A,\qquad (p/s)=(n_i/s)=-1\quad\text{for every }i.$$

**Compatibility.** For positive $d\in\{p,n_i\}$ the quadratic character $(d/\cdot)$ on units modulo $4D$ is even. The input $E$ itself has all prescribed signs, since $(p/E)=(E/p)=-1$ and $pn_i\equiv U_i^2\bmod E$. Choose $E$ or $-E$ to give class 3 modulo 4. This avoids assuming independence of the characters. For the second selection append $-p$ modulo $q$ by CRT since $q\nmid D$. In the unit group of the common modulus the fractions satisfying the two sets of conditions are therefore at least $1/16$ and $1/(8\varphi(A))$, respectively, by the index bound on the intersection of the character kernels with the progression kernel.

**Uniformity.** Use [Lamzouri–Li–Soundararajan, Lemmas 2.1–2.3](https://arxiv.org/html/1309.3595v3#S2.Thmlemma1) with
$$F_\chi(x)=\sum_{m\le x}\Lambda(m)\chi(m)\log(x/m),\qquad
T_\chi(Y)=F_\chi(4Y)-2F_\chi(2Y)+F_\chi(Y).$$
The weight is a nonnegative tent on $[Y,4Y]$ bounded by $\log 2$. For primitive characters the constant and linear terms in $\log x$ cancel. The quadratic term contributes $O(1)$. Lemma 2.3 at $x=100$, taking real parts, gives $|\Re B(\chi)|\ll\log(2\,\mathrm{cond}(\chi))$ since the coefficient of the possible error is at most $2/10$. For modulus $M$, removing prime powers dividing $M$ costs $O(\log(2M))$ on this band by summing over the primes dividing $M$. Consequently
$$T_\chi(Y)=\mathbf1_{\chi\ \mathrm{principal}}Y+O(\sqrt Y\log(2M)).$$
The progression indicator by character orthogonality and each sign factor $(1-\chi)/2$ have coefficient absolute sum one. Their product has sum at most one, with principal coefficient equal to the fraction above. Discarding prime powers of exponent at least two costs $O(\sqrt Y\log Y)$ and discarding $E$ costs $O(\log Y)$. Now $M=4D$ or $4Dq$ has $\log M\ll\log p$. At $Y=X$ take $B$ sufficiently large, and at $Y=S$ use $A\ll\log^2 p$. Dividing by $O(\log Y)$ proves both counts.

## How far this gets

For each $i$ there is a **single** $h_i$ with both $q,s$ dividing
$$V_{h_i}=(h_i^2-5)E+2h_iU_i.$$
Indeed $EV_h=(hE+U_i)^2-pn_i$. The right side has roots modulo both primes, so use CRT. Take one of three consecutive lifts starting at $h\ge3$ to avoid $p\mid h^2+5$, giving $h_i\ll qs$. The same identity proves $(V_{h_i}/p)=-1$ directly. The lift need not satisfy the smaller size hypothesis of the Lean rotation lemma. The index may differ between roots.

Set $W=(p+s)/A$. Reciprocity gives $(q/s)=-1$ because $s\equiv-p\bmod q$ and $q,s\equiv3\bmod4$. Hence $(W/s)=1$. Both target classes $-1/A$ and $-pW$ modulo $s$ are squares, and each contains $\gg p/(AS)$ positive integers through $W$.

**Yet at most $p^{1+o(1)}/(A\sqrt S)$ offsets in the entire interval can succeed.** This upper bound is elementary. Write $r v=W^2$, $st=Ar+1$. For $v\le Y=p/(A\sqrt S)$, each fixed $v$ gives $s\mid p^2+Av$, hence at most $p^{o(1)}$ choices. For $v>Y$ one has
$$t\le(4p^2/(AY)+1)/S,\qquad pt+1=A C_t,\qquad tW=r+C_t.$$
Here $pt+1$ is divisible by $A$ since $st\equiv1\bmod A$ and $s\equiv-p\bmod A$. Thus only $O(Y+1)$ values of $t$ are possible in its single class modulo $A$. Each gives $r\mid C_t^2$ by squaring $tW=r+C_t$ modulo $r$, hence at most $p^{o(1)}$ choices of $r$ and therefore of $s$. All integers being factored are polynomially bounded in $p$. The fraction of successes among the jointly selected primes is at most $p^{-3\epsilon/2+o(1)}$.

**Decision.** Retain the shared-prime construction when testing proposed transfers between the two roots. To obtain a positive lower bound on solutions one must also force correlation with the factors of $W$. Even simultaneous prime signs, common rotation divisibility and both local squares can miss at the same row.

The December 13 scan also checked [the community Lean project](https://github.com/leanprover-community/riemann-hypothesis/commit/6286ac8609d92973a2d35a9afb83bdc22e6fbe86), [Adeel's updated covering certificates](https://github.com/Adeel-19U/erdos-straus-lean/commit/2262b40fa6d9f7d8e18a941099fba6ddb89e4590), [the solver notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420), [exceptional sets](https://arxiv.org/abs/2611.14167v2) and [a related ERH revision](https://arxiv.org/abs/2612.00545v2). These index and repository checks supplied no pointwise divisor assertion. OpenAlex and general web queries were rate limited.
