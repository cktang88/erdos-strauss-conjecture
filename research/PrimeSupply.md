# Even the exact completion at the least nonresidue can miss every polynomial family

**Paper theorem.** Fix any finite set $F$ of primes. For every sufficiently large prime $q$ depending on $F$, a positive lower proportion of the ordinary primes $p$ satisfy all of the following.

* $p\equiv1\bmod840$, the least positive quadratic nonresidue modulo $p$ is $q$, and $p$ has an Erdős–Straus solution.
* There is a profinite integer $z$ missing every primitive polynomially solvable Erdős–Straus class, with
$$
z=p u^2,\qquad z-1=(p-1)v^2,\qquad u,v\in\widehat{\mathbb Z}^{\times}.
$$
* $z_\ell=p$ **exactly** at every $\ell\in F\cup\{q,p\}$. Thus all prime-power divisibility tests at those places for all integer polynomials, including arbitrary affine forms, agree simultaneously.

The density can depend on $F,q$. This strengthens [GlobalMark](GlobalMark.md), which gave neither an exact coordinate at the least nonresidue nor any prescribed least nonresidue. The two [Lean lemmas](../ESC/PrimeSupply.lean) check the height inequality below with `propext`, `Classical.choice` and `Quot.sound`. The proof of the theorem is outside Lean.

## Consequence for one copy of a prescribed prime

Take any positive $E$, put $C=C(E)=\prod_\ell\ell^{\lceil v_\ell(E)/2\rceil}$, $a=E/C$ and $d=qC/a$. Then $ad=qC$ and $a^2d=qE$. For the above $z$, no positive $s$ coprime to $4qC$ satisfies
$$
4qC\mid z+s,\qquad \big(s\mid z+4qE\quad\text{or}\quad s\mid z^2+4qE\big)
$$
with the same $E$. The linear test would be II3 with $e=s$, the quadratic test I3 with $c=a,f=s$, in [Kastoris, Table 1](https://doi.org/10.5281/zenodo.24733277). Coprimality is automatic when $p\nmid s$, since $z$ is a unit outside $p$. This includes all nonsquare $E$ of positive character from the [one-copy test](SquareRow.md#removing-one-copy-on-paper). The exact local data at $q$ and the character and divisors in the theorem cannot force one of these tests over arbitrary compatible residues.

This conclusion has a precise limit. Matching divisibilities of $n+4qE$ for **all places** and all positive $E$ would already imply $z=p$ away from $2q$, by choosing $E$ to cancel $p$ modulo each prime power there. The theorem allows a fixed finite set of exact places. It does not show failure at the ordinary input.

## Setup

Use the seven labels of [Elsholtz–Tao](https://arxiv.org/html/1107.1010v6#S10) with the natural moduli and split roots in the cited table. Enlarge $F$ to include $2,3,5,7$. Choose $Y>\max F$, to be fixed before $q>Y$. Take primes $X<p\le2X$ with

* $p-1=840H$, $H$ coprime to all primes through $q$,
* $p\equiv4\bmod\ell$ for $7<\ell<q$, and $p$ in the **union** of the nonsquare classes modulo $q$,
* $p\equiv-1\bmod b_0$ at one fixed fresh prime $b_0>q$, $b_0\equiv3\bmod4$.

Fix the exact small valuations by single residue classes at $2,3,5,7$. The last requirement gives a dual solution at $(b_0+1)/4$. Reciprocity and multiplicativity give the least nonresidue. The union of progressions has positive relative density. By [GlobalMark (1)](GlobalMark.md#a-regularity-condition-attained-by-ordinary-primes) we may, at a cost below $1/4$ of this population, impose
$$
\#\{t\mid H:t\le T\}\le A\log^3(2T)
$$
with absolute $A$. The argument works uniformly in the chosen class at $q$ as $X$ tends to infinity for fixed $q$.

Freeze $z_\ell=p$ at $F'=F\cup\{q\}$, temporarily keeping the coordinate at $p$ a free unit. For a label with modulus $m$, write
$$
f=\prod_{\ell\in F'}\ell^{v_\ell(m)},\qquad t=\gcd(m,H),\qquad m=ftr.
$$
Here $(f,t)=1$ and $t,r$ can share primes. Keep only labels whose residue is $p\bmod ft$. In particular that residue equals 1 modulo $t$ and, in every even family, modulo 4. By [Pasky's compression](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md#L17-L38) at $fr$ or $fr/4$, the number of candidate labels at fixed $f,r$, before imposing the class modulo $f$ but retaining 1 modulo $t$ and the principal 4, is $O((fr)^{0.81})$ over **all** $t$, with $m\ll(fr)^{O(1)}$.

## Excluding excessive frozen powers

Put $K=10000$. Discard inputs with any retained label satisfying
$$
f>r^K,\qquad f>Y .
$$
We prove that this costs less than $1/4$ for $Y$ sufficiently large depending only on $F$ and then $X$ sufficiently large depending on $q$.

For $f\le\sqrt X$ the extra class $p\bmod f$ costs $O_F(1/f)$ in relative proportion by [Brun–Titchmarsh](https://doi.org/10.1112/S0025579300004708). Overlap with the fixed progression costs a bounded factor at the primes of $F$. At $q$ we are averaging over all $(q-1)/2$ nonsquare classes, so prescribing one class modulo $q^e$ costs $O(q^{-e})$, uniformly in $q$. This follows by applying the bound to each compatible combined progression and dividing by the total prime count. The total loss here is
$$
\ll_F \sum_{\substack{f>Y\\\operatorname{supp}(f)\subset F'}} f^{-0.19+1.81/K}=o_F(1)
$$
by geometric Euler products, uniformly in the extra prime. For $\sqrt X<f\le X^{1.15}$ the elementary cost is $O_{F,q}((1/f+1/X)\log X)$. Multiply this by $O(f^{0.81+1.81/K})$ per $f$ from compression and summing $r<f^{1/K}$. The number of such $f$ is polylogarithmic in $X$, and $1.15(0.81+1.81/K)<1$, giving $o_{F,q}(1)$.

### Large moduli

Suppose now $f>X^{1.15}$. We need more than counting all compressed classes. Evaluate the parameters $a,b,c,d$ of [Kastoris (6)–(7)](https://doi.org/10.5281/zenodo.24733277) at the ordinary integer $p$. These positive rationals have denominators dividing $r$. Indeed each parameter polynomial has coefficient denominators dividing $m$, takes integral values on the label, and $p$ differs from such an input by a multiple of $ft$. The defining equation is
$$
4abcd=p(a+b)+c\quad\text{or}\quad4abcd=pc+a+b .
$$
After multiplying each variable by $r$ the right-hand coefficient slots are $pr^3,pr^3,r^3$ in Type I and $r^3,r^3,pr^3$ in Type II. [PrimeSupply.height](../ESC/PrimeSupply.lean) gives
$$
(ra)(rb)(rc)(rd)\ll p^3r^9 \quad\text{in Type I},\qquad (ra)(rb)(rc)(rd)\ll p^2r^9 \quad\text{in Type II}.
$$
Indeed for $4xyzd=Lx+By+Cz$ with largest summand $Lx$, $yzd\le L$ and $x\le By+Cz\le(B+C)L$.

Every modulus is $O(p^6r^{20})$ by the table. Products of any subset of $a,b,c,d$ are bounded by the scaled product, and additional factors are $4acd-p$, $4acd-1$ or $(a+b)/c$. Hence $f>r^K$ implies $r\le X^{0.001}$ and $f\le X^7$ for large $X$. There are polylogarithmically many choices of $f$. For each fixed $m$ there are $m^{o(1)}$ labels by the divisor bound, including I3 unit roots. Each label determines at most one possible $p$ because $f>X$. Therefore $t\le X^{0.97}$ costs $O(X^{0.971+o(1)})$ candidates in total.

For $t>X^{0.97}$ we have $m>X^{2.12}$. Treat the following families separately.

* II2 is impossible since $m=4acd-1$ is less than four times the Type II scaled product.
* In I1 let $A'=ra,B'=rb,C'=rc,D'=rd$. We only need $m=4ad$. If $pr^3 B'$ or $r^3 C'$ is the largest summand, the product of the other three variables is at most $pr^3$, bounding $A'D'$ immediately. If $pr^3 A'$ is largest, $B'C'D'\le pr^3$ and $A'\le pr^3 B'+r^3 C'$ by the same argument as in the height lemma. Hence $A'D'\le 2p^2r^6$, also impossible.
* In I2, I3, II3 write $m=m_1m_2$ for the principal block and auxiliary block, and split $f,t,r$ accordingly. The splits cost $X^{o(1)}$ for $f,r$. Write $t=t_1t_2$ and enumerate the smaller of $t_1,t_2$ up to $\sqrt X$, since $t\le H<X$. This fixes one block. We have $t_1\mid m_2+1$. Conversely $t_2$ divides $a+c$, $4c^2d+1$ or $4a^2d+1$ respectively, read from the factors of $m_1$. These follow by setting the retained residue to 1 on each block. Thus either direction gives $X^{o(1)}$ further choices by factorization.
* In I4 and II1 put $e\mid a+b$, $c=(a+b)/e$, $m=4ab$. Assume $a\ge b$. If $c\ge X^{0.45}$, II1 gives $4ab\le r(p+e)\le rp+2ra/c$, so $ab\ll rp$. For I4 put $D=rd$ and use $4abcD=rp(a+b)+rc$. Then $b\ll rp/c$ since $c\le2a$, and $(4bcD-rp)a=r(pb+c)$ gives $a\le r(pb+c)$. Thus $ab\ll r^3p^3/c^2+r^2p$, again too small. Otherwise enumerate $c<X^{0.45}$. Allocate $m/4$ between $a,b$ by splitting $f/4,r$ and enumerating the smaller of the two parts of $t$ as before. Since $e\equiv-1\bmod t$, we have $t\mid a+b+c$. The unchosen part of $t$ therefore divides the already known entry plus $c$. This gives at most $X^{0.45+0.5+0.001+o(1)}$ candidates.

These estimates prove the claimed discard independently of any character assumptions beyond the progression.

## Completing the construction

For the remaining primes every retained label satisfies $f\le\max(Y,r^K)$. When $r\le Y^{1/K}$ the bound $f\le Y$ still depends on $Y$. To obtain uniform moments, discard also labels with $r^K<f\le Y$ **only for the purpose of the tail estimate** as follows. They cannot involve $q$ and have no active prime above $Y$. Their full residue would be a unit square everywhere if they hit, since the coordinates through $Y$ are squares and the other powers divide $H$. Thus they can never hit.

For $f\le r^K$ the multiplicity $B_r$ at reduced modulus $r$ satisfies [GlobalMark (2) and (3)](GlobalMark.md#counting-labels-after-fixing-the-divisibility-data) uniformly in $q,Y$. Indeed for $r\le R$ there are $\log^{O_F(1)}(2R)$ choices of $f$, the displayed compression gives $t\ll R^{O(1)}$, and the regularity of $H$ controls the number of $t$ and each $\tau(t)$. Also $\tau(f)\le\log^{O_F(1)}(2R)$ up to a constant. The same polynomial moment proof applies with $tf$ in place of $t$, splitting any factor 4 first in the even families.

Use the [conditional assignment](GlobalMark.md#assigning-the-coordinates) at the unfrozen primes. Labels with $P^+(r)>Y$ have total failure probability below $1/4$ for sufficiently large $Y$ by exactly the same second-moment bound, since $f$ contributes no random choices. For $P^+(r)\le Y$ a hit would require $q\mid f$ by square avoidance. Hence $r\ge q^{1/K}$. The union bound for these labels under the original laws through $Y$ is
$$
\sum_{\substack{P^+(r)\le Y\\r\ge q^{1/K}}} B_r C_0^{\omega(r)}/r.
$$
It tends to zero uniformly in $H$ for fixed $Y$ as $q$ grows, by the dyadic Cauchy and Rankin tail in GlobalMark (3). In particular both failure probabilities together are less than one. Compactness, [Kastoris Lemma 2.1](https://doi.org/10.5281/zenodo.24733277) on units and then restoring the coordinate at $p$ finish the proof.

## Source refresh

The December 12 Chicago search included [modular hyperbolas](https://arxiv.org/abs/2506.04087v1), [least prime nonresidues](https://arxiv.org/abs/2405.13159v2), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [Pasky's sparse construction](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_UNIVERSAL_NR_AUDIT.md), [Adeel's Lean revision](https://github.com/Adeel-19U/erdos-straus-lean/commit/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Wang's AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) and the [finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). No external Lean development is assumed. The hyperbola results inspected do not supply a divisor of either required integer in the exact class.
