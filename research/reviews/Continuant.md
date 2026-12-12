# Independent review of the continuant obstruction

December 12, 2026 UTC. I rebuilt [Continuant.lean](../../ESC/Continuant.lean) at SHA-256 prefix `2de0da50ce0b` against a fresh build of [One.lean](../../ESC/One.lean). The five public theorems `regular_iff`, `rotate_iff`, `rotation_obstruction`, `no_rotation` and `example_583801` use only `propext`, `Classical.choice` and `Quot.sound`. I checked the [research note](../Continuant.md) at `e144959796fd`. Its quantitative result is a paper argument. Lean checks the identification, the three-digit obstruction and the stated part of the example.

## Formulas and counts

[Elsholtz–Tao, Remark 2.5](https://arxiv.org/html/1107.1010v6#S2.SS5.1) gives the underlying polynomial with $(c,e,f)=(u,t,r)$. For the regular word $W=(u-1,1,t-2,1,r-1)$, multiplying the five digit matrices gives first column $(urt-u-r,rt-1)^T$. The determinant is $-1$, so the numerator is exact. No primality assumption is used in `regular_iff`. Multiplying in each of the four other cyclic orders independently gave numerator differences
$$
-r t+r+t+1,\quad -ru+r+t-1,\quad -ru+t+u-1,\quad -tu+t+u+1,
$$
in agreement with the table. Trace invariance alone would not suffice.

For the minus word, the two rotated determinants differ from the original by $r-t$ and $u-t$. A rotation preserving $p$ forces $p=v(t^2-1)-t$. For $p\equiv1\pmod8$, $t$ is 7 modulo 8, and $(t-1)/2$ is 3 modulo 4 and divides $p+1$. The primitive representation of $p+1$ excludes this divisor and also excludes $u=1$, which would give $r\mid p+1$.

For regular rotations the first difference is negative. The fourth could vanish only at $(u,t)=(2,3)$, excluded modulo 5 on the constructed progression. The two middle equalities fix $t$ and give $t\ge ur/2$. Since $rt\ge9$ and $ut\ge3$, one obtains $p\ge5urt/9$ and hence $ur\le\sqrt{18X/5}$. Counting positive integer pairs with this product bound costs $O(\sqrt X\log X)$. This counts possible exceptional **inputs**, with overcounting harmless even at primes having many words.

I checked [Fuchs, Hsu, Rickards, Schindler and Stange, Theorem 1.1(2)](https://arxiv.org/html/2504.20289v1) against the [original source](https://arxiv.org/src/2504.20289v1), `Paper2.tex` lines 480–500. For $x^2+y^2$, the leading coefficient 1 is coprime to $2D=-8$, and $D=-4$ is nonsquare and 4 modulo 8. The shift and scale $A=-1,B=1$ are allowed. The modulus 2415 is odd and coprime to $2DB$, and $1786,1787$ are units modulo 2415. The residue is 1 modulo 105 and 15 modulo 23. Primitivity at odd $p$ forces both coordinates odd and $p\equiv1\pmod8$. Thus $92\mid p+31$. The triple with $r=31,t=3$ exists on the progression, and subtracting the exceptional count preserves the asserted lower bound.

## Finite reproduction

I ran the note's code and independently enumerated $1\le u<p$ and every $r\mid p+u$, recovering $t=(p+u+r)/(ur)$ when integral and applying the congruences. For $p=583801$ this yielded exactly
$$
(u,t,r)=(4,495,295),(4,15,9895),(8,3,25383),(21,335,83),(6346,3,31).
$$
The direct rotation checks passed for both regular expansions. As a different check of the initial misses, the residue sets of divisors of $p(p+q)/4$ modulo $q=3,7,11,15$ are respectively $\{1\}$, $\{1,2,4\}$, $\{1,3,4,5,9\}$, $\{1,2,4\}$. None contains an opposite pair.

## A limitation specific to six digits

The explicit six-digit check cannot simply be imposed on the entire progression after the five-digit exceptional set is removed. In fact **a subfamily of the same order of magnitude still has a six-digit rotation**. Splitting the last digit gives
$$
W'=(u-1,1,t-2,1,r-2,1).
$$
Rotation by three changes the numerator by $(r-1)(t-u-1)$. When $u=t-1$, the rotation reverses the word, hence preserves its continuant.

Apply the same theorem of Fuchs and coauthors with modulus $2415\cdot701=1692915$ and residue $313321$. The modulus is odd, and both $313321$ and $313322$ are coprime to it. The residue reduces to 1786 modulo 2415 and to $-26$ modulo 701. Every resulting odd prime satisfies $p\equiv1\pmod8$ and admits
$$
u=26,\qquad t=27,\qquad r=(p+26)/701\equiv3\pmod4,
$$
because $26\cdot27-1=701$. The six-digit rotation therefore occurs. Removing all possible five-digit exceptions still leaves $\gg X/(\log X)^{3/2}$ such primes. This addition preserves the note's claims for three and five digits, and leaves its individual example intact.

I also compared the [fixed-shift application](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L118-L140), [Bourgain–Kontorovich](https://arxiv.org/abs/1107.3776), the GitHub Zaremba Lean repository search and the [finite verification notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). These results do not force a unit hit at a prescribed prime. The obstruction concerns cyclic reordering in the given formats.
