# Adaptive shifts based on the least quadratic nonresidue

[Local Lean lemmas](../ESC/Adaptive.lean) · [Three Type II rows](TwoShift.md) · [Open goal](Pointwise.md)

Fix $1<\alpha<2$ and a positive integer $K$. There are arbitrarily large primes $q$ with the following property. For each such $q$ there is a reduced arithmetic progression containing infinitely many primes $p$ such that

* $p\equiv1\pmod{840}$ and $q$ is the least positive quadratic nonresidue modulo $p$.
* The dual Type II test fails at **every** $1\le h\le q^\alpha$. There is a later dual hit, so $p$ is solvable.
* For every $1\le h,w\le q^\alpha$, a completion at offset $4h-1$ or a third-row hit at $w$ requires a specified affine cofactor of $(p+4h-1)/4$ or $4pw+1$, respectively, to be composite.

Moreover, infinitely many primes in each selected progression simultaneously miss the **first $K$ nonresidue shifts** (among positive offsets congruent to 3 modulo 4) and the **first $K$ multiples of $q$ above $p/4$** as denominators. These conclusions are unconditional.

**Assuming Dickson's conjecture** on simultaneous prime values of admissible systems of affine linear forms, infinitely many of the primes in each progression have all these cofactors prime. They evade every offset in the range, including both types at the first denominator, and all three Type II rows up to the stated index. This includes the first $\gg q^{\alpha-1}$ multiples of $q$ above $p/4$ as candidate denominators.

The hypothesis for this last step is stronger than anything used in the construction of the progressions. No deduction from GRH is claimed. The obstruction concerns searches whose range depends only on the least nonresidue. The later dual hit makes these primes ineligible for the hypothesis of `Pointwise`.

## Local obstruction

Put $t=4h-1$, $D_h=\{d:d\mid h\}$ and $x=(p+t)/4$. No pair in $D_h$ is opposite modulo $t$, since $0<d+e\le2h<t$. For a unit $z$ modulo $t$, impose

$$
t\nmid dz^i+e\qquad(d,e\in D_h,\quad i=1,2). \tag{1}
$$

Then $D_h\{1,z,z^2\}$ still contains no opposite pair. Cancel the lower power of $z$ in a proposed pair. If the residues of all divisors of $px$, multiplied by one common scalar, lie in this set, the [opposite-residue criterion](Saturation.md) precludes completion. Here $0<t<p$ gives the required coprimality.

A dual hit $t\mid p+4r$ with $r\mid h^2$ would imply $t\mid ep+d$ for some $d,e\in D_h$. Indeed split $r=db$ with $d,b\mid h$, set $e=h/b$, and multiply by $e$. Thus (1) with $z=p$ excludes the dual hit as well. These two local implications are proved in Lean. The construction below is a mathematical argument outside Lean.

## Choosing the exceptional prime and its residue

Fix $\alpha<\beta<2$, let $Y$ be large, and put $H=\lfloor Y^\beta\rfloor$. Then $H\ge q^\alpha$ for $Y<q\le2Y$ when $Y$ is large. Start with all pairs $(q,c)$ where $q\equiv3\pmod4$ is a prime in this interval and $c$ is a nonzero nonsquare modulo $q$. The prime number theorem in progressions gives $\gg Y^2/\log Y$ pairs. First exclude $c\equiv-t\pmod q$ for every $1\le t\le\sqrt Y$, costing $O(Y^{3/2})$ pairs. Then delete pairs by the following three rules.

1. For $h\le H$ with $q\mid t=4h-1$, delete $c$ if $dc^i+e\equiv0\pmod q$ for some $d,e\in D_h$, $i=1,2$. The divisors are units modulo $q$. For each $q$ there are $O(H/Y+1)$ such $h$, and at most $3\tau(h)^2$ deleted values per $h$. This costs $Y^{\beta+o(1)}$ pairs.
2. For $h\le H$ with $q\nmid t$, delete the pair if $c\equiv-t\pmod q$ and (1) fails for $z=q$. For fixed $h,d,e,i$, there are at most $2^{\omega(t)}$ roots modulo $t$ since $t$ is odd and $de$ is a unit. Each class supplies $O(Y/t+1)$ candidates $q$, each fixing $c$. The total is at most $Y^{o(1)}\sum_{h\le H}(Y/h+1)=Y^{\beta+o(1)}$.
3. For $w\le H$, put $W=4w+1$, $b(w)=\prod_{\ell^a\parallel w}\ell^{\lceil a/2\rceil}$. Delete if $4wc+1\equiv0\pmod q$ and some $e\mid W$ has $qe\equiv-1\pmod{4b(w)}$. For fixed $w,e$ the congruence puts $q$ in one class since $\gcd(e,4b(w))=1$, and $c$ is then determined, if it exists. This costs at most $Y^{o(1)}\sum_{w\le H}(Y/\sqrt w+1)\le Y^{1+\beta/2+o(1)}$ pairs.

The elementary divisor bound gives the uniform $Y^{o(1)}$ factors. All costs are $o(Y^2/\log Y)$. Fix a surviving pair.

## The progression and the cofactors

Lift $p\equiv c\pmod q$ to a class modulo $q^2$ so that none of $p+4h-1,4pw+1$ for $1\le h,w\le H$ vanishes modulo $q^2$. In each family there are at most $H/q+1$ indices where the form vanishes modulo $q$, each excluding one lift. Since $H=o(q^2)$ there is an available lift. Use this class modulo $q^3$, choosing any further lift.

For each prime $\ell\le 4H+4$ other than $q$, impose $p\equiv1\pmod{\ell^j}$ with $\ell^j>16H+16$. Also choose a prime $R>16H+16$ with $R\equiv3\pmod4$ and impose $p\equiv-4\pmod R$. Then $1-16w$ never vanishes modulo $R$ for $1\le w\le H$. Chinese remaindering gives a reduced progression $p=P+Mn$. Dirichlet gives infinitely many prime values, which we take sufficiently large. Reciprocity proves the least-nonresidue assertion, and the dual hit at $h=(R+1)/4$ uses $r=1$. For $h\le H$, (1) with $z=p$ follows from rule 1 when $q\mid t$ and from $p\equiv1\pmod t$ otherwise.

Write $m_{q'}$ for $m$ with all factors of $q$ removed. Define the integer affine forms in $n$

$$
B_h=\frac{x}{h_{q'}q^{[q\mid x]}},\qquad
C_w=\frac{4pw+1}{W_{q'}q^{[q\mid4pw+1]}}.
$$

The indicators are constant on the progression. Away from $q$, the valuations at all primes $\ell\le4H+4$ of $x=h+(p-1)/4$ and $4pw+1=W+4w(p-1)$ agree with those of $h,W$, respectively. The prescribed lifts give the exact valuations at $q$. Thus both cofactors are integers, with the denominators dividing the corresponding linear coefficients in $n$.

**If $B_h$ is prime**, there are three cases.

* If $q\mid t$, then $x=h B_h$ and $B_h\equiv p\pmod t$ since $4h\equiv1\pmod t$. All divisors of $px$ lie modulo $t$ in $D_h\{1,p,p^2\}$.
* If $q\nmid t$ and $q\nmid x$, then $p\equiv1\pmod t$ and $x=h_{q'}B_h$. Hence $B_h\equiv h/h_{q'}\pmod t$, and every divisor of $px$ is represented by a member of $D_h$.
* If $q\mid x$, then $q\nmid t$ and $q\nmid h$ since $c\ne0,1$. We have $x=qhB_h$ and $qB_h\equiv1\pmod t$. Multiplying every divisor of $px$ by $q$ puts its residue in $D_h\{1,q,q^2\}$. Rule 2 gives (1).

In all three cases the offset fails.

**If $C_w$ is prime**, suppose $(4j-1)(4k-1)=4pw+1$ with $w\mid j^2$. The same divisibility holds for $k$ because $j+k\equiv4jk\pmod w$ gives $w\mid jk$ after multiplication by $j$, then $w\mid j+k$. As $C_w$ divides one factor, the other divides $G=W_{q'}q^{[q\mid4pw+1]}$. Denote that other factor by $4j-1$ after relabeling. If $4j-1\mid W$, the [factor-to-dual identity](TwoShift.md) with input 1 contradicts the local dual obstruction at $z=1$. Otherwise $4j-1=qe$ with $e\mid W$ and $q\mid4pw+1$. Since $b(w)\mid j$, this contradicts rule 3.

## An unconditional obstruction at the first $K$ adaptive choices

The integer $K$ is fixed before choosing $Y$. For $Y$ sufficiently large, select the $f=2K$ offsets $t_i$ corresponding to the following two families.

* Use $q,5q,9q,\ldots,(4K-3)q$. These are the first $K$ quadratic nonresidues congruent to 3 modulo 4, because $q\equiv3\pmod4$, $4Kq<q^2$, and all other primes below $4Kq$ have symbol 1 by construction.
* Use the first $K$ positive $t\equiv3\pmod4$ with $t\equiv-c\pmod q$. They are at most $4Kq$ and exceed $\sqrt Y$ by the preliminary exclusion. These give exactly the first $K$ possible denominators divisible by $q$.

In particular the indices $h_i=(t_i+1)/4$ are at most $H$, and the two families are disjoint. Write $x_i=A_i B_i$ where $B_i=B_{h_i}$ and $A_i$ is $h_i$ or $qh_i$, respectively. We give details of the adaptation of [Bebeshin, §§3–4](https://doi.org/10.5281/zenodo.24618672) because the moduli here may be composite and the second family has an extra prescribed factor.

**Sieve input.** Take $X<p\le2X$ in the progression. Fix $\delta>0$ sufficiently small in terms of $f$ only, and put $z=X^\delta$. For fixed $Y$ and all sufficiently large $X$, the number of these primes for which every $B_i$ has all prime factors greater than $z$ is

$$\gg_f \frac{X}{\varphi(M)(\log X)^{f+1}}. \tag{2}$$

Indeed primes $v\nmid M$ up to $z$ remove exactly $f$ distinct nonzero classes $-t_i$ modulo $v$, and primes dividing $M$ remove none. Thus the local density is $f/(v-1)$ outside $M$. The product of the surviving densities is $\gg_f(\log z)^{-f}$ by Mertens. The lower-bound fundamental lemma of sieve theory at level $X^{1/3}$ applies for small enough $\delta$. To spell out the error control, for squarefree $d\le X^{1/3}$ coprime to $M$ the total error per $d$ is at most $f^{\omega(d)}E(Md)$, with $E$ the largest prime-count discrepancy in a reduced class in this interval. Bombieri–Vinogradov gives $\sum_d E(Md)\ll_A X/(\log X)^A$ since $M$ is fixed. Trivial progression counting and $Md/\varphi(Md)\ll\log\log (3Md)$ give $\sum_d f^{2\omega(d)} E(Md)\ll_f X(\log X)^{f^2+1}$ by the Euler product. Cauchy–Schwarz absorbs the weighted error into (2). The threshold on $X$ can depend on $M$. The lower-bound constant is uniform in $Y$ because omitting the primes dividing $M$ only increases the density product and preserves the sieve dimension bound.

**Removing accidental completions.** A hit at one selected shift requires $D\mid x_i^2$ with $D\equiv-x_i$ or $4D\equiv-1\pmod{t_i}$. Factor $D=d\prod r_j^{e_j}$ with $d\mid A_i^2$ and one exponent $e_j\in\{0,1,2\}$ per prime occurrence of $B_i$. If all the exponents coincide, split $D=UV$ with $U,V$ each a divisor of $A_i$ times either 1 or the entire $B_i$. This is possible by splitting $d$ across two copies of $A_i$. The first test would give opposite divisors $U,x_i/V$ modulo $t_i$, and the second would give $pU,x_i/V$ since $p\equiv4x_i$. For just those divisors the three-case argument above still works with $B_i$ treated as one block. This contradicts the local obstruction (`Adaptive.no_opposite`).

Thus $B_i=m r l$ with two prime occurrences $r,l>z$ carrying distinct exponents $a,b$. Write $D=d d' r^a l^b$, $d'\mid m^2$. The residue of $B_i$ is fixed and invertible modulo $t_i$, as are the two targets for $D$. For fixed $m,d,d',a,b$ and target, eliminating $l$ fixes $r^{a-b}$ modulo $t_i$. There are at most $2^{\omega(t_i)}$ possible classes of $r$ since $t_i$ is odd.

For fixed $m,r$ the condition $mr\mid B_i$ puts $p$ into one class modulo $Mmr$. Its length parameter $X/(Mmr)$ exceeds $X^{\delta/2}$ for large $X$ since $l>z$ and $B_i\le3X$. Sieve the $f+1$ forms $p,B_i/(mr),B_j$ for $j\ne i$ in this progression up to $y=X^{\delta/C_f}$ for a sufficiently large constant $C_f$. Outside $M$ each sieving prime sees $f+1$ distinct roots since $mr$ has no prime factors below $z$. The upper-bound fundamental lemma at level $X^{\delta/4}$ gives

$$\ll_f \frac{X}{Mmr}\left(\frac{\log(2Y)}{\log X}\right)^{f+1}.$$

Here the progression-count errors sum to $O_f(X^{\delta/4}(\log X)^{f+1})$ by the elementary divisor bound on average. The density product omits only primes up to $4H+4$ and one additional prime $R$.

Finally $m$ has $O_f(1)$ prime factors with multiplicity since all exceed $z$, so $\tau(m^2)\ll_f1$ and the sum of $1/m$ over such rough $m\le3X$ is $O_f(1)$ by Mertens. For each permissible reduced class of $r$ modulo the fixed $t_i$, partial summation of the prime number theorem in progressions gives reciprocal sum $(\log(1/\delta)+o(1))/\varphi(t_i)$ over $z<r\le3X$. Uniformity over the finitely many classes for fixed $Y$ permits dependence on $m$. Dividing the resulting upper bound by (2), the fraction removed is

$$\ll_f (\log(2Y))^{f+1}\sum_{i=1}^f
\frac{\tau(A_i^2)2^{\omega(t_i)}}{\varphi(t_i)}
\le Y^{-1/2+o(1)}.$$

Here $t_i>\sqrt Y$, $A_i=O_f(Y^2)$ and the usual divisor and totient bounds apply. Choose $Y$ large first and then $X$ sufficiently large. A positive fraction of (2) survives. This proves the two simultaneous adaptive failures without Dickson's conjecture. This sieve argument does not control every intervening offset. In particular the unconditional family need not pass the residual tests at 3, 7, 11 and 15. The simultaneous prime-cofactor hypothesis below ensures these additional failures.

## Simultaneous primality and scope

The affine forms $p$, all $B_h$ and all $C_w$ have positive leading coefficients and distinct roots, as seen in the $p$ coordinate from $0,-(4h-1),-1/(4w)$. No prime dividing $M$ divides any value, by the valuation checks and the choice of $R$. Each other prime exceeds $4H+4$, and the $2H+1$ forms exclude at most that many residue classes in total, one per form. Thus the system is admissible. Dickson's conjecture gives simultaneous primality for infinitely many $n$ for each fixed system. This conditional step is the only source of simultaneous primality. The progression construction alone permits composite cofactors.

## Sources checked December 12, 2026 UTC

[Bebeshin, Theorem 1 and §2](https://doi.org/10.5281/zenodo.24618672) prescribes success patterns at the first nonresidue shifts and uses rough cofactors. See also [Liu, pp. 17–19, §2.3](https://doi.org/10.5281/zenodo.24885114) for unequal exponents in the failure argument at the first prime genus witnesses. The sieve inputs are Bombieri–Vinogradov and the fundamental lemma as in Koukoulopoulos, *The Distribution of Prime Numbers*, Theorems 18.9 and 18.11, cited by Bebeshin. Here the range includes *every* shift through a power of the least nonresidue, with the extra simultaneous primality hypothesis for total avoidance. [Kastoris](https://doi.org/10.5281/zenodo.24695011) concerns exact denominator gcds. [Murakami's Lean project](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c/lean/quarter-range) gives conditional Type II modulus avoidance under Dirichlet GRH for a range in terms of the input size. Its conclusions and hypotheses are different.

I also checked the [Potter–Foxworth AI-assisted archive](https://github.com/pottertech/erdos-straus-divisor-residue/tree/49192c51c072ccb1b2765373a56bd2ccf4b9377c), [Wang's research archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) and the [finite notebook project](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). I found no step there forcing these cofactors to split or forcing a hit at a prime with complete Type II failure. No external verification or priority claim is intended.
