# Two return counts can force a quotient

## Two counts with the same source

[Lean proof](../ESC/TwoReturns.lean) · [Reproducible checks](../scripts/quotient_checks.py) · [Reviews](reviews/Quotients.md)

Let $p+t=4K$ and let $D$ be the residues of divisors of $K$ modulo $t$. Count the elements of $D$ that return to $D$ under two different multiplications
$$
P=\#\{a\in D:pa\in D\},\qquad
F=\#\{a\in D:-p^2a\in D\}.
$$
**If $P+F>|D|$, the row works.** Some $a$ belongs to both sets. Choose divisors $x,y$ of $K$ with $x\equiv pa$, $y\equiv-p^2a$. Then $t\mid px+y$, exactly the quotient congruence. The theorem **force** works for any finite source set $B$, replacing $p,-p^2$ by $r,-pr$ and $|D|$ on the right by $|B|$. The target set can be any subset of actual divisor residues.

There is also a test without $P$. When $t$ is coprime to $pK$, a miss forces
$$
2(|D|+F)\le\varphi(t).
$$
Indeed $pa$ for each $a$ counted by $F$ must be outside $D$, and these $F$ distinct extra residues all occur among the divisors of $pK$. Apply the [half-support bound](Saturation.md). This is **second** in Lean. In the other direction, when the half-support bound passes at a prime, $2|D|-P=|D\cup pD|\le\varphi(t)/2$. So $|D|+F>\varphi(t)/2$ then implies $P+F>|D|$.

| $p$ | $t$ | $K$ | $\#D$ | $P$ | $F$ | $\varphi(t)/2$ | A pair $(x,y)$ |
|---:|---:|---:|---:|---:|---:|---:|---|
| 82009 | 47 | 20514 | 16 | 9 | 8 | 23 | $(1,6)$ |
| 69001 | 87 | 17272 | 16 | 7 | 10 | 28 | $(17,4)$ |

The earlier half-support test misses both. The test using $F$ alone detects the first. Counting both returns detects both, including **example69001** in Lean. In these two examples there are no opposite divisors of $K$, so the gain is a Type I hit on the specified row. Neither example establishes global QuickII failure.

The counts use the marked residues $p$ and $-p^2$. They need arithmetic input. For a fixed integer source $a$ and target divisor $x$, a first return forces $t\mid pa-x$. For a target $y$ a second return forces $t\mid p^2a+y$. Thus ratios and squares at several rows with a shared source can be studied using factors of fixed integers. Merely counting rows with favorable individual sizes does not show that both returns coexist.

## The signed argument that led to the test

Paper result. Take a [negative offset](NegativeOffset.md), $p+t=4K$, $c=-p\bmod t$, and put
$$
A=\{2d:d\mid K,\ (d/p)=1\}\pmod t,\quad Pz=c/z,\quad Tz=cz.
$$
The Jacobi coset $J=\{z:(z/t)=(2/t)\}$ contains $A$ and is stable under $P,T$ by sign transfer and $(c/t)=1$. One may restrict to a stable subset, replacing $A$ by its intersection with it. Write $N=|J|$ and count residue pairs without multiplicity
$$
R_i=\#\{(a,b)\in A^2:ab=c^i\},\qquad S=\#\{(a,b)\in A^2:a=cb\}.
$$
These are the ranks of the respective partial permutation matrices over any field. Assume $R_1=0$, the Type II miss. Then
$$
4S\ge R_{-1}+R_3+2|A|-N.
$$
More generally for every $m\ge1$,
$$
4mS\ge R_{1-2m}+R_{1+2m}-(2m-1)(N-2|A|).
$$

Color $A$ red, $PA$ blue and leave the remaining $N-2|A|$ positions empty. This is well-defined by $R_1=0$. On the permutation $T$ the number of directed red-red edges is $S$. Reflection $P$ exchanges colors and reverses edges, giving another $S$ blue-blue edges. Count walks $z,Tz,\ldots,T^{2m}z$ with opposite colors at the endpoints. A red start $z$ and blue end $c/b$ give $zb=c^{1-2m}$. A blue start $c/b$ and red end $a$ give $ab=c^{1+2m}$. Hence the count equals the sum of the two ranks. Each walk has an empty interior position or a same-color edge, because alternating for an even number of steps returns to the original color. Each interior index charges at most $N-2|A|$ starts and each edge index at most $2S$ starts. This works even with repeated vertices.

The first test uses **other integer forms**. For positive-character divisors $d,e$ of $K$, the two incidences are
$$
t\mid4pde+1,\qquad t\mid p^3+4de.
$$
For fixed integer labels across several rows these are divisors of the same two integers independent of the row modulus. Count distinct first residues $2d$ separately in each test. No incidence of $t\mid d+pe$ is required as input. We have no lower bound supplying enough such products across the available rows.

For the full $J$ the uncolored version with $D=\{d\bmod t:d\mid K\}$ and $C=cD\cap(-c^{-1}D)$ has $|D|=2|A|$ and $|C|=R_{-1}+R_3$. Indeed $2D=A\cup(-PA)$ with disjoint signs. Count $z\in2D$ with $-c^2z\in2D$. The factor $-1$ switches signs, so the counts from the two signs are exactly the two products. If both tests miss then $D,-D,C,-C$ are pairwise disjoint. This last observation does not need the negative offset condition when the underlying residues are units.

## Controls and sharpness

At $p=570649$, $t=119$, $K=2^2\cdot3\cdot11\cdot23\cdot47$, $c=75$ has order 48. The last three primes have negative sign. Here
$$A=\{1,2,3,4,6,8,12,16,20,24,30,32,40,45,60,61,80,82,90\}.$$
$R_1=0$ and $N=48$, leaving ten empty positions. The first coordinates of the two products are $6,8,12,16,24,32$ and $1,20,30,40,60,80$. Together they force $S\ge1$. The orbit has only 19 red positions out of 48, and no $\lambda$ satisfies $\lambda/A=A$ (test $\lambda\in2A$). The unique red edge is $32\to20$ with $(x,y)=(1081,6204)$ in $x+py$, sharing the negative factor 47. The coefficient 4 is sharp at $p=4201,t=39,K=1060,c=11,A=\{1,2,4,8,10,20\}$, $N=12$, $R_1=0$, $R_{-1}=R_3=2$, $S=1$.

At $p=82009,t=47$, $K=20514$ and $c=6$. The previous count gives $|D\cup pD|=23$, exactly half. But $|D|=16$ and $C=\{6,12,19,22,27,31,34,46\}$ give $2(|D|+|C|)=48>46$ and $D\cap(-D)=\emptyset$.

## Limit even with every power of the target

At the existing controls $26209,42169$ and $t=19$, $R_1=0$ and $(R_{-1},R_3,S)$ are $(0,0,1)$ and $(0,1,0)$. The new bound is sufficient only. The order-three orbit of 2 has two red positions in the first case and one in the second.

A stronger obstruction occurs at $t=115$, $c=81$ of order 11. Both primes below are $169\bmod840$. The prime pairs are in negative, positive order.

| $p$ | $K$ | $A$ | $S$ |
|---:|---:|---|---:|
| 179089 | $631\cdot71$ | $\{2,27\}=\{2,2c^{-1}\}$ | 1 |
| 198409 | $1601\cdot31$ | $\{2,62\}=\{2,2c^{-3}\}$ | 0 |

Both have identical occupancy counts on every $\langle c\rangle$-coset. Products lie in $4\langle c\rangle$, disjoint from $\langle c\rangle$ since $c\equiv1\pmod5$. Thus every product matrix at $c^j$ is zero in both cases. Both binary and ternary prime-exponent maps are injective. These ranks and orbit counts alone cannot determine the marked quotient. All controls have Type II elsewhere. This leaves open other marked products and arguments using full global exclusion.

[Integer checks of the counts and comparisons](../scripts/quotient_checks.py).

## Live check

December 13, 2026. [OpenAI arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L175-L213) and the existing two-operation test motivate retaining the identified output residues in partial permutation matrices. [Cosets](Cosets.md) and [the earlier two translations](ComponentsPeriods.md) use coset occupancy. Here opposite endpoint colors measure different products in a reflection and a translation. The search covered [random subset sums](https://arxiv.org/abs/2602.05768v2), [entropy and sumsets](https://arxiv.org/abs/2610.11614), [exceptional sets](https://arxiv.org/abs/2611.14167v2), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/60029e42c19e11d5cec2a2b1011456d90c461233), [Pasky](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a) and [notebooks](https://github.com/Tne-max/erdos-straus-solver/commit/8184c788e52f606e793a742729b0d5e74fca3420). No external result is used in the argument.
