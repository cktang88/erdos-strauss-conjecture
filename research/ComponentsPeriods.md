# Two simultaneous translations on a divisor orbit

[Current target](NormRotation.md) · [Single-power windows](JointRow.md) · [Density alone](Saturation.md)

**Paper result.** A short odd relation between two multipliers can force a mark in a single coset. At $p=47041$ a signed rotation yields such a row, even though the full divisor support occupies only 17 of 40 unit classes. The proof uses elementary finite arithmetic. The December manuscripts suggested the choice of simultaneous action. None of their transcendence or monodromy claims is assumed.

## What transfers from family 382

* In [Monodromy and algebraic relations among periods, orbit estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2700-L2765) the authors distinguish a character annihilating a rational span from one detecting a large integral index. Their bound requires a fixed system with Betti lattice, a suitable twist and Hodge comparison, and low-height vectors. Here we can determine the finite orbit exactly. The [finite group measurements](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L1950-L1969) use 2-groups. Our orbit can have odd-order components, so retaining just its dyadic part would miss relations.
* In [Mumford–Tate, simultaneous orbit of a basis](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L309-L356), acting on the whole ordered tuple preserves the action on each basis vector, and the linear span can contain extra operators. The finite analogue is to record both translations on the **same** divisor indicator. One cannot arbitrarily permute a different copy of that indicator for each test. We have no abelian variety realizing these operators with the required comparisons.
* The [odd zeta density proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex#L1060-L1117) detects a proper invariant subspace by a character and rules it out by injectivity on extensions of Tate objects. Here the finite replacement is exact. For $G$ finite abelian and $H=\langle a,b\rangle$, two labels $x,y$ share an orbit precisely when every character trivial on $a,b$ agrees at $x,y$. Apply character separation in $G/H$. Thus the right place to measure occupancy is **within an orbit**. The bounded set of actual divisors need not fill it. Even algebraic independence of all weights in a signed count cannot supply a missing divisor.

The [Lean scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L16-L24) excludes the first two general results from the Comparator statements. The odd-zeta [challenge declaration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.lean#L56-L60) has a placeholder. The separate [library declaration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L11-L20) calls the [assembled proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean). I inspected source only. No external Lean build is claimed.

## A sufficient condition for the missing divisor

Suppose $p$ is prime, $p+s=4qW$ with $q,W>0$ and $0<s<p$. Work in $G=(\mathbb Z/s)^\times$, where $4,q,W,p$ are units by coprimality. For applications take $p$ in a Mordell class and $q$ a prime nonresidue. Set
$$
D=\{u\bmod s:u\mid W\},\quad a=-q,\quad b=-p,\quad H=\langle a,b\rangle .
$$
Assume $a^i b^j=1$ for integers $i,j$ with $L=|i|+|j|$ odd. **Either a direct or a reflected mark is forced** if any $x\in G$ satisfies
$$
L\,|D\cap xH|>\lfloor L/2\rfloor |H|.
$$

Indeed, on a miss the indicator of $D$ cannot be 1 at both endpoints of any multiplication by $a,b$ or their inverses.

* A ratio $u/v=a$ with $u,v\mid W$ gives $s\mid u+qv$. Both $u$ and $qv$ divide $qW$. This is a direct opposite pair and yields Type II on this row.
* A ratio $u/v=b$ gives $d=Wu/v\mid W^2$ and $s\mid d+pW$. Hence $r=Wv/u$ satisfies $s\mid4qr+1$ since $4qW\equiv p$. Either $d$ or $r$ is at most $W$, so [TwoResidues](../ESC/TwoResidues.lean) applies.

Starting at each $y\in xH$, take $|i|$ steps in the indicated $a$ direction followed by $|j|$ in the $b$ direction. This closed walk has at most $\lfloor L/2\rfloor$ occupied positions, counting repeated visits and omitting the duplicate endpoint. Each position in the walk is a permutation of the starting coset. Summing over all starts proves the criterion. Under full QuickII failure the direct outcome is excluded by [transfer](Transfer.md), so the reflected outcome must occur.

**Short relation.** If $s\mid qp^2+1$, then $ab^2=1$ and $H=\langle b\rangle$. On a miss every three consecutive places in a cycle of length $h=\operatorname{ord}_s(b)$ have at most one occupied place. The limit is $\lfloor h/3\rfloor$. If $h$ is even and $W/x^2=b^\tau$ with $\tau$ odd, the count is even because complementation sends $xb^i$ to $xb^{\tau-i}$ without fixed points. The limit then falls to $2\lfloor h/6\rfloor$.

## A rotation passing the first three exclusions

Take $p=47041\equiv1\bmod840$, $E=13$, $U=9306$. Trial division and Euler's criterion give primality of $p$ and least nonresidue $E$. We have $U^2+5E^2=1841p$, $(U,E)=1$, and $q=29\mid U-2E$ has negative character. At $s=55$, $W=406=2\cdot7\cdot29$ and $b=39$ has order 10. In order from exponent zero its powers are
$$1,39,36,29,31,54,16,19,26,24.$$
Here $a=26=b^{-2}$ and $W/2^2=19=b^7$. The coset $2H$ contains the four divisor residues $2,3,7,38$ from $2,58,7,203$. This exceeds the limit. No single prime factor is repeated in $W$, and none of their cyclic subgroups individually yields the power-window hypothesis of [JointRow](JointRow.md) with exponent one. The residues of divisors of $qW$ form
$$S=\{1,2,3,4,7,14,16,21,29,32,38\}.$$
This set avoids its negative. The support $S\cup pS$ has size 17 and generates all 40 units because 2 has order 20 and 3 is outside that subgroup. Thus the strict half-support test fails. The actual ratio is $7/58=b$, giving the small complementary divisor $49$, $r=3364$, and $4qr+1=55\cdot7095$.

**An independent test for the complementary square.** On every row satisfying $s\mid qp^2+1$, the complementary condition $s\mid p^2+4qv$ is equivalent to $s\mid4q^2v-1$ by multiplication by $q$. Thus a sufficient pair of divisibilities for any $u\mid W$ is to split $s=s_-s_+$ with $s_-\mid2qu-1$ and $s_+\mid2qu+1$. This is also necessary for a hit with $v=u^2$, since those odd factors are coprime. If $u^2>W$, its complement $(W/u)^2$ supplies the small divisor on the other side. In the example $u=7$ and $2qu\equiv21\bmod55$. This is a mixed square root of 1, positive at 5 and negative at 11. Testing just the two global signs would miss this square.

For $s=3,7,11$, enumerate $z\mid((p+s)/4)^2$. Neither $4z+p$ nor $4z+1$ vanishes modulo $s$. There is a fixed Type II hit at $s=23$ with $z=148$, so the full exclusion is **not** met.

**Next test.** Use $s\mid qp^2+1$ or $s\mid q^2p+1$, along with $4q\mid p+s$, to prescribe a length-three walk before measuring the divisor support. For the second condition exchange the roles of $a,b$. A factorization producing such an $s$ and enough distinct labels in one orbit at a general residual prime remains missing.

## December 13 checks

The [official history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) and main revision still pointed to the December 12 release. Targeted live arXiv and GitHub searches covered [exceptional sets](https://arxiv.org/abs/2611.14167v2), [practical numbers](https://arxiv.org/abs/2612.01830v1), [Mumford–Tate](https://arxiv.org/abs/2602.19835v3), [OddZeta](https://github.com/Izaak217/OddZeta/commit/28b046a2ba3fa519f8b70559c415aeadaa14c704), [Adeel's newer covering commit](https://github.com/Adeel-19U/erdos-straus-lean/commit/2262b40fa6d9f7d8e18a941099fba6ddb89e4590), [AI divisor work](https://github.com/RakTikoo/erdos-straus-certified-results/commit/2baed8e2c80637dd1e0923cd9313e29e33e61bc9) and [the solver notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). These were index and revision checks. Direct access to Erdős 242 returned HTTP 403. I found no pointwise orbit supply argument in this scan.
