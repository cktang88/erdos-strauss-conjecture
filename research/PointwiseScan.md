# Can one exception force enough others?

December 12, 2026 UTC. [Joint criterion](../ESC/InverseMordell.lean) · [Earlier multiplier test](Strategy.md) · [Inverse data](Inverse.md)

**A restriction on amplification.** Suppose a transfer from $p$ to $n$ can justify joint failure separately at a positive fraction of the prime moduli below, by scaling or inversion preserving failure on each such row. Then $n=p$ for all sufficiently large search bounds. Even arbitrary fractional linear maps with the stated local property yield only $N^{o(1)}$ possible outputs through $N$. The [Lean proofs](../ESC/PointwiseScan.lean) cover the finite-field power identities. The counting arguments are on paper. It allows a different map at each prime. It leaves open transfers using relations between rows.

## Two rows in the same field

For a prime $q\equiv3\pmod4$, $q\ge7$, put $i=(q+1)/4$. For inputs $x\equiv1\pmod4$ define forbidden residues in $\mathbf F_q^\times$ by
$$
D_q=\{-4b:b\mid i^2\},\qquad
I_q=\{-s:a\mid q,\ s\mid 4qa+1,\ s\equiv3\pmod4\},\qquad
A_q=D_q\cup I_q.
$$
All divisors here are positive. The first set is the [dual Type II event](../ESC/Amplify.lean) at $i$. The second uses the full factor condition at $g=q$ before imposing lift filters. Indeed $x\equiv-s\pmod q$ gives $4q\mid x+s$, and $se=4qa+1$ with $a\mid q$ gives a solution by the construction in [Inverse](../ESC/Inverse.lean). Thus an insoluble input in this class must avoid $A_q$ for every such $q$.

Both sets are closed under inversion. In the first use $b\mapsto i^2/b$ and $4i\equiv1$. In the second use $s\mapsto e$ since $se\equiv1\pmod{4q}$. Also $D_q$ contains the three distinct points $-4,-1,-1/4$ from $1,i,i^2$. All these classes are units.

Take $H=\exp((\log N)^{1/4})$, $\mathcal Q=\{q\in[H,2H]:q\equiv3\pmod4,\ q\text{ prime}\}$. By the prime number theorem in progressions $|\mathcal Q|\asymp H/\log H$. With $L=\lceil(\log H)^4\rceil$,
$$
|A_q|\le\tau(i^2)+\tau(4q+1)+\tau(4q^2+1)\le L
$$
except for $o(|\mathcal Q|)$ primes. To see this, the sum of the right-hand divisor counts is $O(H\log^2 H)$. For the first term $\tau(i^2)\le\tau_3(i)$ by comparing prime powers, and summing over all $i\le H$ counts ordered triples of product at most $H$. For the second term sum $\tau$ over all integers through $8H+1$. For the third, count divisors $d\le 4H+1$ and double. The congruence $4q^2+1\equiv0\pmod d$ has no roots for even $d$ and at most $2^{\omega(d)}\le\tau(d)$ roots for odd $d$ by simple-root lifting and CRT. Summing $O(\tau(d)(H/d+1))$ proves the claim.

## Exact obstruction for scaling and inversion

Fix $2\le p,n\le N$ and a constant $\delta>0$. Suppose that for at least $\delta|\mathcal Q|$ primes, $p,n$ are units modulo $q$ and there is a map $T_q(x)=mx$ or $m/x$, $m\ne0$, with $T_q(p)=n$ modulo $q$ and
$$
x\in\mathbf F_q^\times\setminus A_q\quad\Longrightarrow\quad T_q(x)\notin A_q. \tag{1}
$$
This is a uniform implication at the chosen prime. Merely knowing that $p$ and $n$ both avoid the row would be weaker.

Permutation and inversion symmetry give $mA_q=A_q$. Multiplying all its elements and cancelling gives $m^h=1$ for $h=|A_q|$. Thus every such prime with $h\le L$ divides
$$
\prod_{j=1}^L(n^j-p^j)((np)^j-1).
$$
If $n\ne p$, this is a nonzero integer with log absolute value $O(L^2\log N)=o(H)$. The distinct primes required by (1) have total logarithm $\gg_\delta H$, a contradiction. In the inversion-only case the second factors alone suffice and even $n=p$ is impossible. The same proof applies with $D_q$ alone throughout. It applies to simultaneous congruence preservation and does not require denominator-by-denominator division at a multiple.

## More general transformations

Allow any invertible fractional linear map of the projective line over $\mathbf F_q$ taking $p$ to $n$. Weaken (1) to require only that avoidance of $A_q$ on units implies avoidance of $D_q$. The preimages of $-4,-1,-1/4$ then belong to $A_q\cup\{0,\infty\}$. Three distinct preimages determine the map, so at most $(L+2)^3$ values of $n\bmod q$ are possible at each good prime with $|A_q|\le L$. This includes row-dependent translations.

Let $S$ be the possible outputs for a fixed $p$, each allowed its own subset of at least $\delta|\mathcal Q|$ primes. Choose $k=\lceil\log N/\log H\rceil$ distinct primes uniformly without replacement among those with $|A_q|\le L$. For each $n\in S$ the chance all $k$ lie in its subset is at least $(\delta/2)^k$ for large $N$, since $k=o(|\mathcal Q|)$. Yet any choice leaves at most $(L+2)^{3k}$ outputs, by CRT and the product bound $H^k\ge N$. Taking expectations,
$$
|S|\le (2/\delta)^k(L+2)^{3k}
=\exp\!\left(O_\delta((\log N)^{3/4}\log\log N)\right).
$$
This falls far short of contradicting an upper bound $N\exp(-c(\log N)^{3/4})$ by counting outputs alone. Neither theorem assumes the actual sieves use these particular prime rows. They rule out the specified ways of transferring exceptions into such a counting argument.

## A separate bound in the independent model

[Trybushnyi, Proposition 9.1 and the paragraph after Remark 9.2](https://arxiv.org/abs/2611.14167v2) treats independent Type II events and asks about adding Type I. For the two complete search families above, **the same exponent bound holds in this model**, now allowing all $i,g$ rather than just prime moduli. Give each labeled class an independent indicator of mean $w=1/\varphi(m)$ for modulus $m$, modeling all units uniformly. One may instead take $w=1/m$. Conditioning the unit model on $x\equiv1\pmod4$ doubles the inverse-label weights and leaves the dual weights unchanged. In all three variants $w\le1/2$, since $m=4$ supplies no inverse label with $s\equiv3\pmod4$.

For inverse labels $m=4ad$, $s\mid4a^2d+1$, [Elsholtz–Tao, (8.2)](https://arxiv.org/abs/1107.1010v6) bounds the sum of $\tau(4a^2d+1)/\varphi(ad)$ over $X/2\le ad\le X$ by $O(\log^2(2X))$. For dual labels $m=4i-1$, we have $\tau(i^2)\le\tau_3(m+1)$, so their (9.3) gives total weight $O(\log^3(2X))$ through $m\le X$. Dyadic summation gives the same for inverse labels. Thus jointly $\sum_{m\le X}w\ll\log^3(2X)$, summing over labels.

As in Proposition 9.1, let $\Psi$ be any real linear combination of products of distinct indicators of modulus product at most $\xi$, with $\Psi=1$ at the all-zero vector. Centering and normalizing each indicator gives an orthonormal product basis on the same downward-closed support. At zero the squared basis values are products of $w/(1-w)$. Cauchy–Schwarz and the product cutoff give, for $0<\sigma\le1$,
$$
1\le\mathbb E[\Psi^2]\,\xi^\sigma
\prod_{\rm labels}\left(1+\frac{w}{1-w}m^{-\sigma}\right)
\le\mathbb E[\Psi^2]\exp(\sigma\log\xi+O(\sigma^{-3})),
$$
by partial summation of the weight bound. Taking $\sigma=(\log\xi)^{-1/4}$ gives $\mathbb E[\Psi^2]\ge\exp(-O((\log\xi)^{3/4}))$ for large $\xi$. This statement concerns the specified independent model and product cutoff. Real residue events have dependencies, including incompatible classes at the same modulus. An argument exploiting them is outside this bound.

**Where to look next.** A successful amplification must evade these restrictions, for instance by proving an implication from joint failure at several different moduli without preserving individual rows. A concrete test is to exhibit a nonidentity output surviving at a positive fraction of the prime rows using a relation with a different index. Merely adding the inverse family to the independent model does not change the exponent.

## Source refresh

I checked [Dahan v1](https://arxiv.org/abs/2611.08717), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), arXiv search, DataCite, Zenodo, and public GitHub Lean and notebook results. Dahan's full-set estimate has exponent $5/7$ with a logarithmic correction. Its stronger component bound has extra hypotheses. Trybushnyi's full-set bound has exponent $3/4$. Both allow isolated exceptions. [Issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952) remained closed with five comments. [Auro Zera](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/tree/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/tree/6c7e053153ba8e71600b82f01b77ad9830844cfa), [Hughes](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984), [Pasky](https://github.com/pasky/erdos-straus/tree/47629cb612e0859e19aa919e531e8149d5bf2e87) and the [finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) returned unchanged heads. The [previous claim review](ClaimsUpdate.md) still applies. The OpenAlex query was rate limited. This was a targeted search.
