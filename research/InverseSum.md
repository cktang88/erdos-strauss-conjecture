# Sparse hits after imposing the sum condition

[Inverse rectangle](Dedekind.md) · [Lean bridge](../ESC/InverseSum.lean) · [Exact sum](../scripts/inverse_sum.py)

**A growing family of searches misses almost every prime.** For a [primitive reciprocal hit](Unitary.md) write $pt+1=4dav$, $a<v$, $a+v=tu$ with the short-root condition $t^2\le4da^2$. Fix $0<\kappa<2\log2-1=0.38629\ldots$. Put
$$
\alpha=(1+\kappa)/\log 2,\qquad
\delta=2-\alpha+\alpha\log(\alpha/2)>0.
$$
The number of primes $X<p\le2X$ admitting **any** such hit with $du\le(\log X)^\kappa$ is
$$
\ll_\kappa X(\log X)^{-1-\delta+o(1)}.
$$
This is a paper bound using unconditional spectral and prime-distribution theorems. The Lean results are the arithmetic lemmas below. The estimate also gives relative density zero in each Mordell progression by the prime number theorem in progressions. It gives no relative bound inside the much thinner set left by all the other sieves.

In particular, for any fixed number of top dyadic rectangles with $N=\lfloor p/(20q\,2^i)\rfloor$, the quotient bound $u\le p/(qN)$ in [Box.encode](../ESC/Dedekind.lean) is bounded in terms of $i$. Even letting $q$ run through all eligible primes up to $(\log p)^{\kappa'}$ for $\kappa'<2\log2-1$ gives hits on a density-zero set of primes. Take $\kappa>\kappa'$ to absorb constants. This limits lower bounds that would use only these bands. Larger $du$, unrestricted [norm divisors](NormDivisor.md), the other root orientation and Type II remain available.

## The exact sum at a fixed input

Write $m=4du$, $C=4du^2$. The equations imply
$$
s=ma-p,\quad w=mv-p,\quad sw=p^2+C.
$$
[InverseSum.balanced](../ESC/InverseSum.lean) proves $m<p$, $p/m<s<p<w<mp$ from the ordered short-root hypotheses. [InverseSum.primitive](../ESC/InverseSum.lean) proves $\gcd(a,v)=1$ iff $\gcd(a,u)=1$, since $a$ is coprime to $t$.

For prime $p$ coprime to $m$, the count for $d=q$ in a rectangle at scale $N\ge4$ is exactly
$$
\sum_{1\le u\le p/(qN)}
\sum_{\substack{sw=p^2+C,\ 0<s<w\\
mN\le s+p\le2mN\\
16q(w+p)^2\le(mp)^2\le25q(w+p)^2}}
\sum_{e\mid u}\frac{\mu(e)}{me}
\sum_{j=0}^{me-1}\exp\left(2\pi i\,j(s+p)/(me)\right).
$$
Here $q$ satisfies the rectangle's sign and size assumptions and $p\equiv1\bmod4$. Insert $[a+v=tu]$ before counting pairs, then use the determinant identity. Conversely orthogonality imposes $me\mid s+p$, equivalent to $me\mid w+p$ since $me\mid C$ and $p$ is a unit. At $e=1$, [NormDivisor.decode](../ESC/NormDivisor.lean) recovers $t$ with the same quotient and $pt+1=4qav$. For the other terms $e\mid a$ is the additional test. Möbius inversion gives exactly primitivity. Thus each admissible factor pair contributes zero frequency $\varphi(u)/(mu)$ before the nonzero frequencies correct it.

Run `python3 scripts/inverse_sum.py` with SymPy. For all negative primes $11\le q\le127$ at each input, the script collapses the complete sums by orthogonality and accumulates the zero modes as exact fractions. The display rounds to nine decimal places. Each row counts its own closed interval.

| $p$ | $i$ | Factor pairs before congruence | Zero modes | Other modes | Hits |
|---|---:|---:|---:|---:|---:|
| 534601 | 0 | 4 | 0.007789462 | 0.992210538 | 1 |
| | 1 | 10 | 0.005180533 | −0.005180533 | 0 |
| | 2 | 10 | 0.001833214 | −0.001833214 | 0 |
| | 3 | 26 | 0.002321310 | −0.002321310 | 0 |
| 729242089 | 0 | 6 | 0.004315158 | −0.004315158 | 0 |
| | 1 | 8 | 0.002823376 | −0.002823376 | 0 |
| | 2 | 7 | 0.000691045 | −0.000691045 | 0 |
| | 3 | 30 | 0.002431140 | −0.002431140 | 0 |

This varies over 13 and 11 seeds respectively. The single hit is $(q,u,a,v,t)=(13,3,3863,30358,11407)$. The second input has [Type II at index two](Blind.md). No claim about a counterexample follows.

## Proof of the density bound

The strategy compares how often primes divide $p^2+C$ on two spaces. On the prime line $p$ there are typically about $\log\log X$ small prime factors. In a generic balanced determinant representation the two diagonal entries together typically have twice that many. The two tails can both be bounded, with a saving from the target congruence on the second space.

### Prime line

Fix $d,u$ in the stated range, so $C,m$ are bounded by fixed powers of $\log X$. Set $L=\log\log X$, $z=X^{1/L^2}$. Use primes $7\le\ell\le z$ with $\ell\nmid C$ and call one split when $(-C/\ell)=1$. Their total reciprocal mass is $L+o(L)$, the split mass $L/2+o(L)$, uniformly. Indeed the excluded prime divisors contribute $o(L)$ by Mertens. For each fixed $\epsilon>0$ discard primes through $\exp((\log X)^\epsilon)$ at cost $\epsilon L+O(1)$. Above this, [Siegel–Walfisz, equation (1)](https://arxiv.org/html/2011.06627v2#S1), applied in the reduced classes modulo $4C$ with a sufficiently large exponent, gives equidistribution by partial summation. The nonprincipal quadratic character splits those classes equally. Let $\epsilon$ decrease to zero.

Write $S(p)$ for the number of these primes dividing $p^2+C$. Only split primes contribute. Put $j=\lfloor(\alpha-1)L\rfloor$. A squarefree product $b$ of $j$ split primes is $X^{o(1)}$, and the condition $b\mid p^2+C$ selects $2^j$ unit classes modulo $b$. By Brun–Titchmarsh in each such class,
$$
\sum_{X<p\le2X,\ p\ {\rm prime}}\binom{S(p)}j
\ll\frac{X}{\log X}\,\frac{(\sum_{\ell\ {\rm split}}2/(\ell-1))^j}{j!}.
$$
Divide by $\binom{\lceil\alpha L\rceil}j$ and use Stirling. The number with $S(p)\ge\alpha L$ is at most
$$
X(\log X)^{-1-(\alpha\log\alpha-\alpha+1)+o(1)}.
$$

### Determinant representation and uniform congruence count

For a hit the positive integral matrix $H=\left(\begin{smallmatrix}s&p\\p&w\end{smallmatrix}\right)$ has determinant $C$. Write $H=g^\top A g$ with $g\in\mathrm{SL}_2(\mathbb Z)$ and $A=\left(\begin{smallmatrix}a_0&b_0\\b_0&c_0\end{smallmatrix}\right)$ reduced with $2|b_0|\le a_0\le c_0$. Choose a shortest primitive vector, extend to an oriented basis and shear the second vector. Then $a_0\ll\sqrt C$, $c_0\ll C$, and $a_0\mid C+b_0^2$. Thus at most $O(\sqrt C)(\log X)^{o(1)}$ reduced forms occur, by the divisor bound for each $b_0$.

Choose dyadic $1\le R\ll m$ with $R\le p/s<2R$. For $U=C^{-1/4}A^{1/2}$ and $V=\operatorname{diag}(\sqrt R,1/\sqrt R)$ one has
$$
\|UgV\|_F^2=(Rs+w/R)/\sqrt C\le 10X/\sqrt C
$$
for large $X$, since $sw=p^2+C$. Both multipliers and their inverses have polylogarithmic norms. Thus we need a translated Frobenius ball $B$ in $\mathrm{SL}_2(\mathbb R)$ of volume $W\asymp X/\sqrt C$, normalizing the integral lattice to covolume one.

For clarity, the uniform estimate used for **each** residue class $\gamma$ of determinant one modulo $n$ is
$$
\#\{g\in B\cap\mathrm{SL}_2(\mathbb Z):g\equiv\gamma\bmod n\}
=\frac W{|\mathrm{SL}_2(\mathbb Z/n)|}+O(X^{1-\eta})
$$
for an absolute $\eta>0$. Here is the translation argument. On the mean-zero space of the quotient by the principal congruence subgroup, normalized averaging over any such ball has operator norm $O(W^{-\sigma})$ for some uniform $0<\sigma<1$ by [Gorodnik–Nevo, Theorem 4.5](https://arxiv.org/html/0903.1515v1#S4.Thmtheorem5) and the [uniform integrability bound in §1.5](https://arxiv.org/html/1009.5217v1#S1.SS5) for this simply connected isotropic group. The measure is absolutely continuous. Only volume enters the operator bound.

Take Haar-mass-one bumps of radius $\rho=X^{-\sigma/10}$ at identity and a lift of $\gamma$, placing the second bump at $h\gamma$ with $h$ near identity (a right translate of the first). The lifts exist by elementary generation over prime powers and CRT. In quotient Haar measure of total mass $I=|\mathrm{SL}_2(\mathbb Z/n)|$, each bump has $L^2$ norm $O(\rho^{-3/2})$, since these neighborhoods project injectively by normality. The matrix coefficient of the unnormalized average between them is $W/I+O(W^{1-\sigma}\rho^{-3})$. Unfolding counts each lattice point in the coset with the indicator averaged over left and right perturbations of radius $\rho$. Enlarging and shrinking the radius of the original Frobenius ball by relative $O(\rho(\log X)^{O(1)})$ sandwiches the actual count, because conjugations by $U,V$ cost only powers of $\log X$. The relative volume change has the same bound by Cartan integration ($\|g\|_F^2=2\cosh r$ with radial density proportional to $\sinh r$). These errors give the claimed power saving. This derivation avoids assuming that a theorem for centered lattice balls automatically applies to moving translates.

### The target residue and a weighted upper sieve

Use $x$ for the off-diagonal entry of a variable matrix $g^\top A g$ and $s,w$ for its diagonal. Modulo $m$ require $x$ a unit and $s+x=0$. This costs a factor **at most $1/m$** in the local density. Indeed $s$ must be a unit. Adding any multiple of the first column of $g$ to the second leaves $s$ fixed and sends $x$ to $x+ks$, so one of the $m$ choices works. This argument retains the target even if $A$ is singular modulo $m$.

For each of the sieve primes $\ell$ above, let $g$ be uniform in $\mathrm{SL}_2(\mathbb F_\ell)$. Write $\chi=(-C/\ell)$. The local probabilities are
$$
a_\ell=\Pr(x=0)=\frac{\ell-1}{\ell(\ell+\chi)},\qquad
b_\ell=\Pr(sw=0)=
\begin{cases}
2(2\ell-1)/(\ell(\ell+1))&\chi=1,\\
0&\chi=-1.
\end{cases}
$$
Indeed the first column is uniform nonzero. Its norm $s$ vanishes on two lines in the split case and on no such vectors otherwise. For $s\ne0$, $x$ is uniform under the same shear. Then $sw=0$ iff $x^2=-C$. For $s=0$, $sw=0$ always and $x\ne0$. The events $x=0$ and $sw=0$ are disjoint. These primes are coprime to $m$.

Take $\theta=1-\alpha/2$. Sieve out $x=0$ at every sieve prime. Additionally, independently at each prime with probability $\theta$, sieve out $sw=0$. For a matrix with $x=p$ prime in $(X,2X]$, its survival probability is $(1-\theta)^{S(p)}$. To bound the expected number of survivors, use Bonferroni through the least even integer $k\ge100L$. For a product $b$ of at most $k$ sieve primes, the expected intersection has the target density at $m$ times $\prod_{\ell\mid b}(a_\ell+\theta b_\ell)$ by CRT in the main term. The counting error summed over all these intersections stays $O(X^{1-\eta+o(1)})$, since $b\le z^k=X^{o(1)}$ and even counting all residue classes modulo $mb$ costs $(mb)^{O(1)}$.

The sum of the local probabilities is $(1+2\theta)L+o(L)$. The absolute tail beyond $k$ in the product expansion is bounded by $\sum_{j>k}(4L)^j/j!\ll e^{-100L}$. Hence the expected count is
$$
\ll (W/m)(\log X)^{-1-2\theta+o(1)}+X^{1-\eta+o(1)}.
$$
Each matrix with $x=p$ and $S(p)<\alpha L$ survives with probability at least $(1-\theta)^{\alpha L}$. Divide by this quantity, then sum the reduced forms and the $O(\log(2m))$ scales. Since $W\sqrt C\asymp X$ and $2\theta+\alpha\log(1-\theta)=\delta$, the number of low-count hits for these $d,u$ is at most
$$
(X/m)(\log X)^{-1-\delta+o(1)}.
$$

Finally $\sum_{du\le(\log X)^\kappa}1/(4du)\ll (1+L)^2$. The high-count estimate used no target, so it costs the full number of pairs $(\log X)^{\kappa+o(1)}$. The identity $\alpha\log\alpha-\alpha+1-\kappa=\delta$ proves the claim. For any **fixed** finite menu take $\kappa=0$ in the exponents and sum directly, giving $\delta=1-(1+\log\log2)/\log2$.

## Scope of the search

On December 12 Chicago, [Adeel's updated table proof](https://github.com/Adeel-19U/erdos-straus-lean/blob/62c6a467e2c50da86b65e09d205042ab1ec75b9b/optimality/Xi5/SmallTau.lean) covered named small parameters. I checked [Wang's dispersion module](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/blob/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d/lean4/ErdosStraus/BilinearDispersionCore.lean), [Pasky's Kloosterman comparison](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/Z53_HYPKLOOST.md), the [finite notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and the arXiv and OpenAlex results. [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) remained first in the exact ASCII arXiv update query. None of these sources supplied a pointwise lower bound for this sum. The [problem page](https://www.erdosproblems.com/242) returned 403.

[Ford–Qian](https://arxiv.org/html/1910.02832v2#S1) study divisors of polynomial values at integer inputs and give estimates up to $y\le X^{1-\epsilon}$. Here one needs prime inputs and divisors on the scale of $X$ divided by a polylogarithm. The determinant representation and the extra congruence density address this range for an upper bound. The external papers and Lean projects were consulted as sources, without rebuilding their proofs.
