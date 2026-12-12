# The first two coefficient ranks can both fail

[Lean bounds](../ESC/Rank.lean) · [Reproduction](../scripts/rank_probe.py) · [Remaining implication](Remaining.md) · [Type II rows](Transfer.md)

Order the positive **squarefree** quadratic nonresidues modulo $p$ by increasing value, starting at rank one. The rank of a Type I hit here refers to the coefficient $d$ of `SquarefreeHit`. The offset $s$ and the gcd of the three denominators play different roles.

At the residual prime **166184929**, both Type II rows fail for $1\le i\le22$. Neither $d=43$ nor $d=47$ works for any admissible $a,s$. The next coefficient, $59$, works with $a=2,s=135$, since

$$
4\cdot2^2\cdot59+1=135\cdot7,\qquad
166184929+135=4\cdot2\cdot59\cdot352087.
$$

The first Type II hit occurs at $i=23$ in the second row. Put $x=41546255$ and $r=4842815$. Then $r\mid x^2$ and $91\mid x+r$. In particular this prime satisfies `QuickII`. The example rules out prescribing the first two ranks after 22 failed indices. It leaves the full implication `Missing` open.

## Three searches at a fixed coefficient

Fix $0<d<p/2$ and an odd prime $p$. A hit requires $a>0$, $2ad<p$, $15\le s<p$ and positive integers $e,u$ with

$$se=4a^2d+1,\qquad s+p=4adu.$$

Choose positive exclusive limits $S,E,U$ such that $(4d+1)p^2\le4d^2SEU^2$. Try all three rows, retaining only candidates satisfying the hit conditions.

| Outer index | Inner divisor | Reconstruction |
|---|---|---|
| $s<S$, $s\equiv-p\pmod{4d}$ | $a\mid(s+p)/(4d)$ | $u=(s+p)/(4da)$ |
| $e<E$, $pe\equiv-1\pmod{4d}$ | $a\mid(pe+1)/(4d)$ | $s=(4a^2d+1)/e$ if integral |
| $u<U$ | $s\mid p^2+4du^2$ | $a=(s+p)/(4du)$ if integral |

The second row follows by subtracting $se-1$ from $(s+p)e$. For the last, $(s+p)^2+4du^2=4du^2se$. Finally $2adu<p$ and $se\le(4d+1)a^2$ give

$$4d^2seu^2\le (4d+1)(2adu)^2 < (4d+1)p^2.$$

Thus some row contains the given witness. Lean proves the product inequality as `ESC.fixedD_product` and the equivalence for each $a,s$ as `ESC.fixedD_windows_iff`. The reverse direction just forgets the bounds and uses the two factor equations. This argument specializes the [window method](Windows.md) to one coefficient.

Take $S=E=4dL$, $U=L$, where $L$ is the least positive integer with $64d^4L^4\ge(4d+1)p^2$. The first two rows each use one residue class because $p$ is invertible modulo $4d$. There are at most $3L-1$ outer indices, hence $O(1+\sqrt p/d^{3/4})$ plus divisor enumeration. Summing over $d\le D$ costs $O(D+\sqrt p D^{1/4})$ outer indices even before the character filter. This counts neither factorization work nor the number of divisors. It gives no bound on the first successful rank.

## Numerical checks

Run from the repository root with Python 3.8 or newer.

```sh
python3 scripts/rank_probe.py 2689 7257721 166184929 175948081
```

| $p$ | First Type II $(i,\text{row},r)$ | Failed coefficients | First successful $(d,a,s)$ in this search |
|---:|---:|---:|---:|
| 2689 | $(4,2,104)$ | 13 | $(17,15,1391)$ |
| 7257721 | $(15,2,93025)$ | 37 | $(41,835,99)$ |
| 166184929 | $(23,2,4842815)$ | 43, 47 | $(59,2,135)$ |
| 175948081 | $(18,1,18)$ | 31, 37 | $(62,158984,21192079)$ |

The script verifies primality by trial division, checks both divisor alternatives at 3, 7 and 11, and tests the two Type II rows independently of the Type I search. It forms all divisors of $x^2$ as products of two divisors of $x$. At $166184929$ the limits $L$ for 43 and 47 are 385 and 360. The last row uses trial division along the progression $s\equiv-p\pmod{4du}$. These finite examples were first found by direct enumeration of $a$ and $s\equiv-p\pmod{4da}$ and then checked using the three searches. As a regression check, the first six ranks at each of 48 residual primes below $10^5$ agreed with [the direct Python test](../scripts/probe.py) on all 288 hit predicates, 195 positive. The numerical examples are computational checks. Lean verifies the general localization.

## Source comparison, December 12, 2026 UTC

* [Bebeshin](https://doi.org/10.5281/zenodo.24618672) prescribes patterns at the first nonresidue **shifts** congruent to 3 modulo 4. A fixed $d$ here still allows many shifts. [Kastoris](https://doi.org/10.5281/zenodo.24695011) studies exact common divisors and proves almost-all results. An exceptional set may contain the primes singled out by long Type II failure.
* [Murakami](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c/lean/quarter-range) obtains Type II modulus avoidance under Dirichlet GRH for exponents below $1/4$. Avoidance of small moduli controls the first row. The second row tests a different index, as [the transfer](Transfer.md) shows.
* [Di Vito](https://github.com/DiVitoTommaso/egyptian-fractions-depth/tree/89321c2fdb7366d00aedf859f7a10a04ab2b51c4) studies the least successful denominator offset. [Hughes's AI-assisted Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) analyzes Type II failure at fixed shifts. The [notebook repository](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) reports finite searches over its own parameters. None of these comparisons supplies a pointwise bound on the rank defined here. No external proof is imported.
