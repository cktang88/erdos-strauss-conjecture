# Absorbing the quotient test into a common scale

[Lean](../ESC/DyadicSupport.lean) · [Odd filter](reviews/MarkedSpectrum.md) · [Original reduction](RemainderPair.md)

**Checked equivalence.** For the primes under the full Type II exclusion in the [queue](../WORKQUEUE.md), the remaining construction can use only remainders. Find positive integers $g,a,b$ with
$$
4\,C(ga,gb)=g^2,\qquad C(x,y)=xy-(p\bmod x)y-(p\bmod y)x .
$$
Here $g$ may be a proper divisor of the gcd. Even $0<4C(ga,gb)\mid g^2$ suffices at any positive $p$. This removes the quotient marks from the construction by enlarging the range of indices. It leaves the existence question open.

## A synchronized lift

For $C(a,b)>0$, write $Z(a,b)=\lfloor p/a\rfloor+\lfloor p/b\rfloor+1$. For every $g>0$, **scale_iff** gives
$$
g\mid Z(a,b)\quad\Longleftrightarrow\quad C(ga,gb)=g C(a,b).
$$
Indeed the two quotient residues modulo $g$ plus one sum to an integer strictly between zero and $2g$, necessarily $g$ when divisible by $g$. Thus $Z(a,b)=gZ(ga,gb)$. The gap claim follows in both directions from $xyZ(x,y)=p(x+y)+C(x,y)$. A negative scaled gap is truncated to zero in Lean and cannot meet the positive equality.

One can start with the odd part $m$ of $4C(a,b)$ dividing $Z(a,b)$, e.g. by the [same-pair filter](AdelicPair.md) for primitive indices under its hypotheses. Lift both indices by $m$. At every subsequent doubling of $x,y$, the gap doubles exactly when the two residues modulo $2x,2y$ fall in opposite halves (**halves**). Equivalently the next two quotient bits are complementary. After $v_2(4C(a,b))$ successful doublings one has $g=4C(a,b)$ and the square target above. A failed bit cannot be compensated for by later successes on this pair, by **scale_iff**. Starting from any remainder match gives this target directly by **of_match**.

Conversely $C(ga,gb)=gu$ for some $u>0$ when the gap is positive. If $4gu\mid g^2$, write $g=4uk$. The balance identity gives
$$
4u d ab=p(a+b)+u,\qquad d=kZ(ga,gb).
$$
This yields denominators $dua,dub,pdab$ unconditionally (**extract**). The scale can be arbitrarily composite. This argument handles nonprimitive indices and uses no primality assumption. The theorem **conjecture_iff** uses the original reduction for the other direction under the exclusions.

## Forcing from a strip

At $p=4M+1$ take $a+b=mu$ for $m\equiv3\bmod4$. Write
$$
R=(p\bmod 4ua)b+(p\bmod 4ub)a .
$$
The Lean theorem **strip** forces the square target from
$$
4uab-5u < R < 4uab+3u .
$$
Indeed $R+u\equiv p(a+b)+u\equiv0\bmod4u$, so the only possible value is $R=4uab-u$. Both endpoints can occur. At $p=2521$ the triples $(u,a,b)=(1,1,2),(2,1,29),(4,3,9)$ have respective values $R=3,230,444$, hitting the lower endpoint, desired value and upper endpoint.

**Limit of continuity arguments, on paper.** Fix $S=mu$ and vary $a\le S/2$, $b=S-a$. The signed displacement in lattice units is
$$
D(a)=\frac{R+u-4uab}{4u}=\frac{pm+1}{4}-a(S-a) Z(4ua,4ub).
$$
Inside a constant-$Z$ interval, consecutive entries decrease by $(S-2a-1)Z$. This is at least two except possibly for the final step to the center of an even sum with $Z=1$. Thus sign change on one such interval does not generally force zero. At $p=2521,u=2,m=19$, the step from 16 to 17 keeps $Z=34$ and jumps from $7$ to $-163$. These controls make no Type II exclusion. To force a zero by small consecutive steps, a construction would have to use quotient changes or move between different sums.

## Scope and refresh

All ten Lean theorems use only subsets of the three standard axioms. The December 13 scan covered [arXiv revisions](https://arxiv.org/abs/2611.14167v2), [adjacent practical numbers](https://arxiv.org/abs/2612.01830v1), [OpenAI's release history](https://github.com/openai/math/blob/main/history.md), [Pasky's AI campaign](https://github.com/pasky/erdos-straus), [Adeel's Lean work](https://github.com/Adeel-19U/erdos-straus-lean), [depth results](https://github.com/planicrand/erdos-straus-depth-lean) and [solver notebooks](https://github.com/Tne-max/erdos-straus-solver). This calculation uses integer scaling on a single pair throughout. It does not invoke external tensor or asymptotic results.
