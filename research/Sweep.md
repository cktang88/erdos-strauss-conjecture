# Five residue tests at a large prime

[Reproduce in Python](../scripts/large_g.py) · [Large-prime specialization](LargeG.md) · [Dual cutoff](../ESC/DualFactor.lean)

## A restriction when the second index is zero

Take a prime $p$ in the six Mordell classes, $t\equiv3\pmod4$, $t\ge19$, and a prime $q>6t$ dividing $K=(pt+1)/4$. For a successful nonunit pair $(k,a)$ write
$$
t\equiv-1\pmod{4k},\quad t\mid a+(k/a)q,\quad d=K/(kq),\quad st=4da^2+1.
$$
Here $a\in\{2,3,6\}$. The integer $s$ satisfies $p+s=4dau$ for $u=(a+(k/a)q)/t$.

For fixed $q,t$ the five targets for $-q$ are $2,3,2/3,3/2,6$ modulo $t$. The denominators in each eligible case are invertible. All pairwise cross-differences are nonzero with absolute value at most 16. Hence at most one pair works. Also $J(q,p)=J(q,t)$ by [reciprocal sign transfer](SmallK.md). As $kq\equiv-a^2\pmod t$ and $J(k,t)=1$ by $t\equiv-1\pmod{4k}$, every match has $J(q,p)=-1$.

Mark the row when $\ell q\mid K$, where $\ell$ is the least nonresidue of $p$. Then $\ell\mid d$. Write $s=x_0+4\ell i$, $t=t_0+4\ell j$ with positive least residues as in [LargeG](LargeG.md). If $t<s$ and $i=0$, necessarily $j=0$.

**For $\ell\le19$, every marked success with $t<s$ and $i=0$ already implies Type II.** Indeed
$$
19\le t<s<4\ell,\quad s\equiv t\equiv3\pmod4,\quad
4\ell a^2\mid st-1,\quad J(-s,\ell)=-1.
$$
The last sign follows from $p\equiv-s\pmod\ell$ and reciprocity. The finite loop `small_seeds` over $\ell\in\{11,13,17,19\}$ leaves only $(\ell,t,s,a)=(13,31,47,2)$. Thus $k=2,d=91$ and $31p+1=728q$, so $p>1200$. Since $p\equiv5\pmod{13}$ and $p\equiv1\pmod3$, $39\mid p+8$. The dual test at $h=10$ works with $r=2\mid100$, within the cutoff. This is a paper argument with a finite arithmetic check.

The next seed 23 already admits a local example. At $p=21917809$, the four initial offset filters pass. Take $q=503963,t=55,s=87,k=a=2,d=299$. Both indices vanish and there is no divisor of $K$ equal to $-1$ modulo 55. This input has fixed Type II at index 6 with $r=68924$. The example concerns the local constraints only.

## Finite experiment

Run `python3 scripts/large_g.py`. The scope matches [fiber.py](../scripts/fiber.py) with 1,732 primes below $10^7$ passing the initial filters. Use $19\le t\le199$, $t\equiv3\pmod4$, $11t^2<p^2$, $44z^2<p^2$ for each prime $z\mid K$, and no divisor of $K$ equal to $-1$ modulo $t$. There are 44,357 retained rows, 6,191 with opposite divisors. Each distinct prime $q>6t$ in a row counts once, regardless of multiplicity. Input counts mean at least one row.

| Condition | $(p,t,q)$ | Rows | Inputs |
|---|---:|---:|---:|
| Large prime | 50,550 | 40,754 | 1,732 |
| Also negative | 22,007 | 17,773 | 1,730 |
| Negative with some $4k\mid t+1$ | 13,211 | 11,082 | 1,730 |
| One of the five tests succeeds | 584 | 547 | 479 |
| Success with $t<s$ | 448 | 411 | 370 |
| Marked and negative | 1,700 | 1,695 | 1,170 |
| Marked success | 59 | 59 | 59 |
| Marked success with $i=0$ | 23 | 23 | 23 |
| Marked success with $t<s$ | 42 | 42 | 42 |
| Marked success with $t<s$ and $i=0$ | 7 | 7 | 7 |

The pairs $(2,2),(3,3),(6,2),(6,3),(6,6)$ contributed 245, 106, 113, 78 and 42 occurrences. Among 3,510 rows having both opposite divisors and an eligible negative prime, 2,963 missed all five tests. On the 1,253 inputs with no test success, the first Type II rescue was fixed only for 675, dual only for 37 and both for 541. The first index was 5 for 565 inputs and 6 for 441. The latest was 27 at 8803369, using fixed divisor 121. All 1,253 had Type II within the proved cutoff. As a separate check, only two occurrences worked as dual moduli on their own rows. Both used $t=179,q=1231,h=308,r=98$ at $p=5897329,7965409$.

## Source checks and proof scope

The refreshed [general theorem](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Optimality/GGeneral.lean) gives sufficient conditions. The [new exact lists](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Xi5/ZLists.lean) concern the [positive $\tau$ and $\tau^{-1}$ obstruction](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Xi5/TauGeneral.lean#L13-L28). Here the sign is negative in $p\equiv-t^{-1}\pmod q$. I also checked [Dahan](https://arxiv.org/abs/2611.08717), [Trybushnyi](https://arxiv.org/abs/2611.14167) and the [finite verification notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb).

OpenAI's [December 4 family 381](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/381.md) has six manuscripts. Their main claims have different scopes.

| Manuscript source | Claimed result |
|---|---|
| [Khovanov detection](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/build/X-head.tex) | Independent skein classes on homotopy four-spheres obstruct smooth standardness, one-handle omission and three-handle omission. |
| [Gluing and sweep operators](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026/build/F-intro.tex#L36-L53) | For the specified surgery with nonsingular matrix, the puncture evaluation has cohomology dimension equal to the order of first homology. |
| [Knotted sphere](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-smoothly-knotted-two-sphere-with-infinite-cyclic-knot-group-December-4-2026/build/K-introduction.tex#L20-L29) | A smoothly knotted two-sphere in standard $S^4$ has infinite cyclic knot group and is topologically unknotted. |
| [Monopole degrees](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/build/D-intro.tex#L32-L54) | Infinitely many pairwise nondiffeomorphic smoothings have Yamabe invariant at most $-8\sqrt2\pi$ on $S^4$ and spins of $L(n,1)$ for positive odd $n$. |
| [Exact Yamabe invariant](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/build/E-introduction.tex#L13-L29) | One exotic four-sphere has that exact value with no conformal class attaining it. |
| [Connected sums](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-connected-sum-monoid-of-smooth-homotopy-four-spheres-December-4-2026/build/M-intro.tex#L54-L150) | A free cyclic submonoid exists, the full monoid is not finitely generated, and nonempty sums on disjoint index sets of a specified family can be distinguished. |

The [Lean endpoint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Geometry/SmoothPoincare.lean#L71-L80) uses an exotic sphere existence theorem to refute the smooth conjecture directly. I did not build the dependency tree. The useful distinction in the [counting argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/build/E-introduction.tex#L142-L164) is between a separately evaluated nonzero count modulo three and a comparison theorem transporting it. For our rows, forcing a negative prime supplies a factor. It leaves the residue match unproved. The survey shows why the five tests alone cannot supply that implication in the tested range.
