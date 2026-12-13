# How much radical supply can coexist with a missed divisor?

[Rotations](NormRotation.md) · [Two progression tests](../ESC/TwoResidues.lean) · [Earlier height applications](Heights.md) · [Previous fixed-list obstruction](NormSwitch.md)

**Decision.** Use the December 12 contact estimates to control repeated prime factors when a separate argument needs that input. A growing list of complementary norms with near-maximal individual radicals can miss **every** short row of both types for the same prime label. Below is an unconditional proof on paper. It also explains why one should keep the seed fixed when trying to exploit rotations.

## What the two OpenAI components offer

* The [moving binary forms theorem, lines 174–197](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L174-L197) allows the divisor to move, with a cost proportional to its logarithmic coefficient height for fixed degree, field degree bound and tolerance. For $m$ fixed distinct positive $v_i$ take $F=Y\prod_i(X^2+4q v_iY^2)$ at $[p:1]$. The primitive coefficient vector contains 1, the roots are simple, and the count is exactly $\log\operatorname{rad}(\prod_i(p^2+4qv_i))$. The claimed lower bound is $(2m-1-\eta)\log p-O_{m,\eta}(1+\sum_i\log(1+4qv_i))$. This yields the [earlier corollary](NormDivisor.md#moving-binary-forms-applied-to-the-norms) for subpower coefficients. In the range below, $q$ alone costs order $\log p$. One cannot discard this cost or use the fixed-degree constant for a growing product.
* One can instead fix the [Vojta boundary](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L287). Take $x=[p^2:4q]$ on the projective line with boundary $0,\infty,-v_1,\ldots,-v_m$. These points are distinct, the boundary has normal crossings, the point has degree one and the field discriminant term vanishes. With big bundle $\mathcal O(1)$ the log canonical degree is $m$. For fixed $v_i$ and sufficiently large $p$, the exceptional points are avoided by height. The claimed bound is
$$
\log\operatorname{rad}\!\left(2pq\prod_i(p^2+4qv_i)\right)\ge(2m-2\varepsilon)\log p-O(1).
$$
Indeed the coordinates are coprime and $p^2>4q$ here. Removing the primes $2,p,q$ leaves a loss of $\log(2pq)$. This gives joint control for a fixed list even with variable $q$. The [integral-section theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L436-L455) cannot directly give finiteness for these points. Even the coordinates meet $0,\infty$ at varying primes over the standard integral model. Removing the primes over $p,q$ from the base separately at each input changes the ring.

These applications are conditional on the cited statements. I checked the [formal scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md) and paper hypotheses without replaying that external library. The following test uses neither statement.

## A simultaneous obstruction with primitive signed rotations

Fix $0<\alpha<1/2$ and $\alpha<\delta<1$. Write $Q=P^{1-\alpha}$ and $H=P^\alpha$. For all but $o(P/\log P)$ Mordell primes $P\le p\le2P$ there are $\gg Q/\log Q$ primes $q\in[Q,2Q]$ with **all** the following properties for sufficiently large $P$.

1. $\chi_p(q)=-1$. There are $0<E,U<p$ with $\chi_p(E)=-1$, $(E,U)=1$, $p\mid U^2+5E^2$ and $q=|2E\pm U|$ for one sign.
2. There is no $0<s<p$, $p+s=4qW$, $r\mid W^2$ with $s\mid4qr+1$. The alternative tests $s\mid4q^2r+p$ and $s\mid4q^2r+1$ also miss at every such row. The number of available rows is $\asymp H$.
3. For **every** positive integer $v\le H$, including all $v\le W$ in every such row,
$$
\operatorname{rad}(p^2+4qv)> P^{2-\delta}.
$$

One can take $\delta$ arbitrarily small by choosing $\alpha$ smaller still. For every fixed $m$, the joint radical over $v=1,\ldots,m$ also exceeds $P^{2m-m\delta}$ up to a constant depending on $m$. A shared prime divides the difference of the indices, since the norms are coprime to $4q$. For example if $m\delta<1$, this already supplies the displayed scale for the Vojta input after including $p,q$.

### Supply of negative primes

Let $L$ count primes in $[Q,2Q]$, so $L\asymp Q/\log Q$. Sum over **all** integers $a\in[P,2P]$. Expanding the square gives
$$
\sum_a\left|\sum_{\substack{Q\le q\le2Q\\q\ \mathrm{prime}}} (a/q)\right|^2
\ll PL+Q\log Q\,L^2 .
$$
The diagonal is trivial. Each off-diagonal sum is over a nonprincipal character of modulus $qq'$ and uses [Pólya–Vinogradov](https://arxiv.org/abs/1107.0381). The number of exceptions to an absolute inner sum at most $L/2$ is $O(P/L+Q\log Q)=o(P/\log P)$. By reciprocity, at every remaining Mordell prime at least $L/4$ labels have the required negative sign. The prime number theorem in fixed progressions gives $\asymp P/\log P$ Mordell primes here.

### Realizing the labels

In $\mathbb F_p$ take $\lambda^2=-5$. Both $2\pm\lambda$ are nonzero squares since $(5\pm\lambda)^2=10(2\pm\lambda)$ and $\chi_p(10)=1$. Let $e_\pm$ be the representatives in $[1,p-1]$ of $q/(2\pm\lambda)$, both negative in character. If $2e<p+q$ for either representative, take $E=e$, $U=|q-2e|$. If $2e>p+q$, take $E=p-e$, $U=q+2E$. Both constructions give the required root, sign and size. Equality can hold for at most one representative since the two residues are distinct. If $q\mid E$ then $E=qj$ with $j\le2H$, and $p$ divides the positive integer $(1\pm2j)^2+5j^2=O(H^2)<p$. Thus $(E,U)=(E,q)=1$.

### Few labels can hit

For a short row, $p/(4q)<W<p/(2q)\le H$. A successful $r$ would yield $v=W^2/r$ with $s\mid pW+v$, by multiplying $4qr+1$ by $v$. Allow even $v>W$ so both orientations are covered. For either two-copy test, multiply $4q^2 r+B$ by $4v$ and reduce using $4qW\equiv p\pmod s$. This gives $s\mid p^2+4Bv$. For $B=p$, cancel $p$ since $s<p$ and $p$ is prime. For fixed $p,W,v$, each divisor $s$ of any of the three resulting integers determines at most one $q$. Thus the number of labels admitting any success is at most
$$
\sum_{1\le W\le H}\ \sum_{v\mid W^2}\big(\tau(pW+v)+\tau(p+4v)+\tau(p^2+4v)\big)\le H P^{o(1)}=o(L)
$$
by the elementary divisor bound. This holds for every $p$ in the range.

### Few labels have even one deficient radical

The integers $N=p^2+4qv$ in the claim determine the triples $(p,q,v)$ uniquely. Two distinct Mordell primes differ by at least 24, whereas $4qv\le8P$. Once $p$ is known, $q>H$ and primality make the factorization $qv$ unique in the given ranges.

If $\operatorname{rad}(N)\le P^{2-\delta}$ then $d=N/\operatorname{rad}(N)\ge P^\delta$ and $d\operatorname{rad}(d)\mid N$. Since $N\ll P^2$, the number of such integers is at most
$$
O\left(P^2\sum_{d\ge P^\delta}\frac{1}{d\operatorname{rad}(d)}\right)
\ll_\epsilon P^{2-\delta(1-\epsilon)}.
$$
Indeed $\sum_d d^{-\epsilon}/\operatorname{rad}(d)$ converges for each $\epsilon>0$ by the Euler factors $1+1/(\ell(\ell^\epsilon-1))$. Choose $\delta(1-\epsilon)>\alpha$. The count is $o(PL/\log P)$, so only $o(P/\log P)$ choices of $p$ can lose $L/8$ or more labels to even one deficient radical. Combining the three estimates proves the claim.

**Scope.** The seeds vary with $q$ and may be composite. This argument leaves the proposed fixed least-nonresidue seed untouched. It imposes no Type II exclusion, and supplies no failed prime for the conjecture. The useful next distinction is which simultaneous contact information controls a factor in the target class for one of the few labels attached to a *single* seed.

## Source refresh

The December 13 check found [OpenAI's December 12 merge](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) still current. The joint arXiv search included [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) and [Vojta's harder implication](https://arxiv.org/abs/2609.36300v1). GitHub searches covered [Adeel's new certificates](https://github.com/Adeel-19U/erdos-straus-lean/commit/2262b40fa6d9f7d8e18a941099fba6ddb89e4590), [Lean abc audit tooling](https://github.com/conao3/lean-abcbound/commit/ec2e5d780888dba776bd6781305a5ef75f08bf61), [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) and the [solver notebook](https://github.com/Tne-max/erdos-straus-solver/commit/8184c788e52f606e793a742729b0d5e74fca3420). OpenAlex rate-limited the lookup and Problem 242 returned 403. No external numerical claim enters the proof.
