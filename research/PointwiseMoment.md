# Limits of positive moments for the joint prime sieve

[Finite Lean steps](../ESC/PointwiseMoment.lean) · [Independent model](PointwiseScan.md) · [Short sieve](../ESC/TypeII.lean)

**Paper result.** Consider a nonnegative function $F$ on a full period of unit residues in one of the six Mordell progressions. Suppose $F\ge1$ wherever both solution searches miss. Suppose $F$ is a signed sum of functions, each depending only on a residue modulo some $n\le D$ dividing the period. This includes signed sums of products of congruence indicators when each product has least common multiple at most $D$. Under uniform sampling of these unit residues,
$$
\mathbb E F\ \ge\ D^{-1/2-o(1)}.
$$
This uses the **actual joint residue law**, including overlap, incompatibility and all interactions up to the stated level. The exponent is sharp if one uses only the common obstruction from unit squares. A second bound below recovers the $3/4$ exponent up to $o(1)$ for sieves using at most one large prime per solution modulus.

For primes $X<p\le2X$ in the progression let $P$ count those primes. An upper bound on the number of misses of the form
$$
\sum_p F(p)\le P\,\mathbb E F+\text{nonnegative error}
$$
cannot fall below one even with $D=X^{2-\epsilon}$ for any fixed $0<\epsilon<2$, since the main term alone is at least $X^{\epsilon/2-o(1)}$. A proof could exploit a **signed** deficit from that main term, stronger arithmetic conditions on the input, higher levels, or a majorant that works only on primes. No assertion about the actual number of prime misses follows.

## Full prime equivalence and unit squares

Work in one fixed Mordell class modulo 840. Use the following positive-integer labels at $X>840$.

* Dual, $m=4i-1<2X$. For $b\mid i^2$ the hit is $p\equiv -4b\bmod m$.
* Inverse, $m=4ad$ with $ad<X$. For $s\mid 4a^2d+1$, $s\equiv3\bmod4$, the hit is $p\equiv-s\bmod m$.

These labels together are exact for solvability at the primes of the interval. By [sol_iff_shortSieve](../ESC/TypeII.lean), a solution gives $s\mid ap+u$, $0<s<p$, $2ua<p$, and either $s+1=4uad$ or $s+p=4uad$. In the first case take $i=uad,b=u^2d$ and multiply $ap+u$ by $4ud$ modulo $s$. In the second, $s\mid u(4a^2d+1)$ and $\gcd(s,u)=1$ since $s+p=4uad$ and $p$ is prime. Conversely the dual label gives the [dual construction](../ESC/Transfer.lean), and the inverse label gives the [factor construction](../ESC/Inverse.lean). No cutoff on $d$ or $u$ individually is imposed beyond these label ranges.

Let $M$ be the lcm of 840 and the moduli in the two ranges, including empty lists. Our primes are units modulo $M$. A dual modulus divisible by $p$ would have to equal $p$ and has the wrong residue modulo 4. Inverse moduli have no prime factor this large.

Every unit square modulo $M$ misses all labels. For a dual label, each divisor $c\mid i$ satisfies $(c/m)=1$ by [jacobi_of_neg_one](../ESC/SieveDepth.lean). Split $b$ into two such factors, so $(-4b/m)=-1$. For an inverse label satisfied by $z^2$ we would have $4d\mid z^2+s$ and $s\mid4a^2d+1$, giving $(d/z^2)=-1$ by [typeI_sign](../ESC/Remaining.lean). Here $z$ is odd, so this is impossible. The obstruction concerns the two prime criteria, not actual solvability at composite squares.

## A small probability space preserving the relevant marginals

It suffices to build a second distribution with uniform marginals modulo every $n\mid M$, $n\le D$, relative to the chosen progression, and appreciable mass on the joint misses. Indeed expectation of $F$ is unchanged term by term. The conclusion then follows from nonnegativity. [PointwiseMoment.lower](../ESC/PointwiseMoment.lean) formalizes the rational finite form with one distinguished seed and exact moment equalities. The distribution and analytic estimates here are paper arguments.

At prime powers over $2,3,5,7$ independently take uniform lifts of the prescribed class. They are always squares, by the unit-square criterion modulo powers of 2 and odd-prime lifting. At each other prime $\ell\mid M$ select a square or nonsquare sign, then sample independently and uniformly within that sign at the full prime power. Each sign has half the units. The required sign law must have independent fair marginals on every set of primes with product $\le D$, while giving high mass to all squares.

Assign distinct monic irreducibles $P_\ell\in\mathbf F_2[z]$ of constant term 1 with
$$
\deg P_\ell\le\log_2\ell+O(1).
$$
For primes in $[2^j,2^{j+1})$ one can use degree $j+C$ for a fixed large $C$, by the elementary prime upper bound $O(2^j/j)$ and the [irreducible count](https://arxiv.org/html/2102.02831v2#Thmlemma2) $\sim 2^k/k$ in degree $k$. Thus every subset with product $\le D$ has total degree at most an integer
$$
k=\log_2 D+O(\log D/\log\log D),
$$
since $r$ distinct primes have product at least $r!$.

Use the binary vector space $V=U/U^2$, where $U$ is the multiplicative group of units modulo $z^{k+1}$ over $\mathbf F_2$. Its order is $2^{\lceil k/2\rceil}$ since squares have arbitrary even coefficients above the constant and zero odd coefficients. Each allowed subset of $[P_\ell]$ is linearly independent. A dependence would make a nonempty squarefree product $P$ of degree $\le k$ a square modulo $z^{k+1}$. Differentiating gives $z^k\mid P'$, impossible since $P'\ne0$ and $\deg P'<k$. [PointwiseMoment.noSquare](../ESC/PointwiseMoment.lean) checks this contradiction with the nonzero derivative as a hypothesis. Equivalently a square modulo $z^{k+1}$ of degree $\le k$ is already a square polynomial.

Take a uniform linear functional on $V$, selecting square at $\ell$ exactly when it vanishes at $[P_\ell]$. All required marginals are uniform. The zero functional gives all squares with probability $2^{-\lceil k/2\rceil}$, proving the first bound. The use of distinct irreducible locators is related to [binary generalized Goppa codes](https://arxiv.org/html/2102.02831v2#Thmdefinition1). The product budget replaces an ordinary limit on the number of coordinates.

**Sharpness for the square obstruction alone.** Take $D\le X^{2-\epsilon}$. Include all squarefree $b\le\sqrt D$ coprime to 210 in a set $B$, so $|B|\asymp\sqrt D$. Every prime factor $\ell$ is available in the full period by taking $a=1,d=\ell<X$. The function
$$
F_0(x)=\left(\frac1{|B|}\sum_{b\in B}(x/b)\right)^2
$$
is nonnegative and one on squares. Each term after expansion has modulus at most $D$. The distinct characters are orthogonal on the fixed progression, hence $\mathbb E F_0=1/|B|$. This proves sharpness for functions required to majorize squares alone. $F_0$ need not majorize all misses.

## A stronger bound for moduli with at most one large prime

Put $L=\log D$, $y=L^{3/4}$. Consider any finite selection of the dual and inverse labels above with **at most one distinct prime exceeding $y$** in each modulus. Allow arbitrary powers of that prime and arbitrary factors supported at primes through $y$. Suppose $F$ still uses only terms of modulus at most $D$ and must dominate misses of this selection. It suffices here that all selected label moduli be $\le D^A$ for a fixed $A$. Then
$$
\mathbb E F\ge\exp(-L^{3/4+o(1)}).
$$
In particular using all prime powers or allowing one large prime with smooth cofactors cannot yield a power saving by this main-term argument. This statement requires domination on the **restricted** misses.

### Mass estimates

Let $N_m$ be the number of labels of modulus $m$, including repetitions. Uniformly for $R\ge2$,
$$
\sum_{m\le R}\frac{N_m}{\varphi(m)}\ll\log^3(2R),\qquad
\sum_{m\le R}\frac{N_m^2}{m}\ll\log^B(2R)
$$
for some absolute $B$. The first follows from [Elsholtz–Tao (8.2)](https://arxiv.org/html/1107.1010v6#S8.E2) dyadically for inverse labels and [(9.3)](https://arxiv.org/html/1107.1010v6#S9.E3) for dual ones since $\tau(i^2)\le\tau_3(4i)$.

For the second bound the dual estimate follows by the ordinary divisor moments. For $m=4ad$, Cauchy bounds $N_m^2$ by $\tau(m/4)\sum_{ad=m/4}\tau(4a^2d+1)^2$. In a dyadic box with larger side $H$ (upper endpoint), fix the variable on the shorter side. The remaining polynomial $P$ has values at most $5H^3$ and at most $2^{\omega(r)}$ roots modulo $r$, by the linear or quadratic congruence and simple-root lifting at odd primes. All values are odd.

Uniformly in the fixed variable, $\sum_{n\le H}\tau(P(n))^4\ll H\log^{O(1)}(2H)$. Indeed for $H\ge5$ discard at most four prime occurrences exceeding $H$, then group the remaining prime occurrences greedily into products $\le H$. Each successive pair of groups has product $>H$, so at most eight groups occur. Thus
$$
\tau(P(n))^4\ll\sum_{r\mid P(n),\, r\le H}\tau(r)^{32}.
$$
Sum first over roots modulo $r$ and use $\sum_{r\le H}\tau(r)^{33}/r\ll\log^{O(1)}(2H)$ by Euler products. Cauchy in the box, $\tau(ad)\le\tau(a)\tau(d)$ and summing the dyadic boxes prove the stated second bound.

Write $\omega_y(m)$ for the number of distinct prime factors $\le y$ and $\sigma=L^{-1/4}$. For moduli with exactly one large prime $q=q(m)$,
$$
\sum_{m\le D^A}\frac{N_m}{\varphi(m)}2^{\omega_y(m)}q^{-\sigma}\ \le\ L^{3/4+o(1)}. \tag{1}
$$
To see this, write $m=q^j t$ with $t$ supported on primes $\le y$. Terms with $t>\exp((\log L)^3)$ have negligible total. The same holds for $j\ge2$ if additionally $q^j>\exp((\log L)^3)$. Indeed, Cauchy with the second mass bound reduces these tail estimates to bounding the sum of $4^{\omega_y(m)}/m$ on the tails up to powers of $L$, using $m/\varphi(m)\ll\log(2m)$. For $t$ use Rankin's bound with exponent $1/\log y$. The modified Euler product is $\ll(\log y)^{O(1)}$ since $\ell^{1/\log y}\le e$ for $\ell\le y$, and the tail factor is $\exp(-(\log L)^3/\log y)$. For $q^j$ with $j\ge2$ use exponent $1/4$ since $\sum_{q,j\ge2}q^{-3j/4}<\infty$. The unrestricted remaining factor costs at most a power of $L$.

Also terms with $\log q>L^{1/4}(\log L)^2$ are negligible by the same Cauchy bound and the exponential weight. Consequently the remaining $m$ satisfy $\log m\le L^{1/4+o(1)}$. Take a common upper limit $R$ with $\log R=L^{1/4+o(1)}$. For fixed $r>2$, Hölder with measure $1/m$ gives
$$
\sum_{m\le R}\frac{N_m2^{\omega_y(m)}}m
\le
\left(\sum_{m\le R}\frac{N_m}m\right)^{1-2/r}
\left(\sum_{m\le R}\frac{N_m^2}m\right)^{1/r}
\left(\sum_{m\le R}\frac{2^{r\omega_y(m)}}m\right)^{1/r}.
$$
The final sum inside parentheses is $\ll_r\log(2R)(\log y)^{O_r(1)}$ by Euler products. Use $m/\varphi(m)\ll\log\log(3R)$, then let fixed $r$ be arbitrarily large to obtain (1).

### Compressing the actual residue law

Begin with the uniform progression law for the small-prime coordinates through $y$. All are squares with probability at least $2^{-\pi(y)}$. Conditional on this event, call $w_q$ the probability over the remaining coordinate at $q$, **after fixing the small coordinates**, that any label for $q$ succeeds. Every such label requires a nonsquare at $q$, so $w_q\le1/2$. The conditional expectation of $\sum_q w_q q^{-\sigma}$ is at most a constant times (1). Indeed the union bound costs $1/\varphi(m)$ per residue times at most $\varphi(840)$ for the progression, and imposing small squares inflates this by at most $2^{\omega_y(m)}$. Hence for at least half the small square choices the sum is $\le L^{3/4+o(1)}$.

For each such good choice, group the large primes in increasing order into consecutive blocks. Close a block when its accumulated $w_q$ reaches $1/4$, leaving at most one final lighter block. Each block has total $<3/4$ and thus misses all its labels with probability at least $1/4$. For the minimum prime $b$ of each block,
$$
\sum_{\rm blocks} b^{-\sigma}\le1+4\sum_q w_q q^{-\sigma},
$$
by charging each block after the first to the preceding one. The number $K$ of subsets of blocks with product of their minima $\le D$, including the empty subset, satisfies
$$
K\le D^\sigma\prod_{\rm blocks}(1+b^{-\sigma})\le\exp(L^{3/4+o(1)}).
$$

Supply two bits per block by linear forms on $r_0$ independent fair bits, where $2^{r_0}>D^\sigma\prod_{\rm blocks}(1+3b^{-\sigma})$. Such forms can be chosen jointly independent **on every allowed subset**. Indeed choose their coefficient vectors independently and uniformly. For a nonzero dependence supported on a specified set of blocks there are three possible nonzero pairs of coefficients per block, and each dependence has probability $2^{-r_0}$. The same product estimate and union bound prove existence with $r_0\ll L^{3/4+o(1)}$.

For each block mix four probability laws with equal weights to recover its uniform local law, with the law coded by 00 supported on misses. Take this first law uniform conditional on missing, then split the nonnegative residual equally among the other three. Use independent local randomization given the bits. For any $n\mid M$, $n\le D$, the blocks touched by $n$ have product of minima at most $n$. Thus their joint law is the original independent uniform one. When all seed bits vanish every block misses, and the small-prime-only labels already miss. For other small choices retain the original law. This preserves every required marginal and puts mass at least $2^{-\pi(y)-1-r_0}$ on misses, taking the worst seed length over good choices. This proves the second bound.

## Search and implications

The starting comparison was [Trybushnyi v2, Proposition 9.1](https://arxiv.org/html/2611.14167v2#S9) for independent Type II indicators with a product cutoff, and [the earlier two-family estimate](PointwiseScan.md). [Limited independence](https://arxiv.org/abs/0801.0059v3) motivates the high-mass exceptional atom. Here dependence is governed by the lcm rather than a fixed number of coordinates.

The December 12 Chicago refresh of arXiv, OpenAlex and GitHub found [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) still first in the exact ASCII revision search. I compared [Adeel's audit revision](https://github.com/Adeel-19U/erdos-straus-lean/tree/b6dec06efb3d9dbc717c395482b2ac55ae369ae1), [Wang's Lean collection](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [Pasky's joint tests](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and [OpenAI's December release](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). I found no pointwise positive estimate for the full union. No external Lean development is imported.

**Next test.** To extract power savings in this approach, use genuinely coupled moduli with two or more distinct large primes. To reach zero exceptions one must also overcome the first bound, for instance by an arithmetic comparison that distinguishes prime inputs from the constructed distribution on unit residues. The result imposes no limit on a direct descent using the actual factorization at a single input.
