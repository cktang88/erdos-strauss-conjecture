# When three offsets really are necessary

[Five Lean theorems](../ESC/AllColumns.lean) · [Enumeration](../scripts/projective_span.py) · [Independent enumeration](reviews/AllColumns.md) · [Why spanning a nonresidue suffices](ProjectiveTensor.md)

Fix a prime $p\equiv1\bmod4$ and let $N$ be its least positive quadratic nonresidue. A projected pair consists of divisors $a,b$ of the same $K$ with $a\equiv\pm b\bmod t$. Allow $4K=p+t$ for $0<t<p$ and $4K=pt+1$ for **every** $t>0$. Its column $\nu(ab)$ records the parities of the prime exponents. The binary span uses the same prime coordinates across all rows. If it contains $\nu(N)$ then [ProjectiveTensor.force](../ESC/ProjectiveTensor.lean) gives a solution. This remains true if we first adjoin $\nu(j)$ for $1\le j<N$ since all these signs are positive. The enlarged version follows on paper by multiplying the signs. The challenge is to generate the target independently of a solution.

## A strict separation

Take $p=14401\equiv121\bmod840$, $N=11$. The following three pairs have product $11\cdot9840^2$. **mixed** checks the rows and the product in Lean.

| Offset | Row | $K$ | $a$ | $b$ |
|---:|---|---:|---:|---:|
| 31 | Direct | 3608 | 11 | 82 |
| 319 | Reciprocal | 1148480 | 1 | 320 |
| 359 | Direct | 3690 | 10 | 369 |

**No two offsets can generate this target**, even allowing any number of pairs on both row types at each. If we adjoin all primes below 11 for free, no single offset works. Two now suffice since the direct columns multiply to $11\cdot5\cdot246^2$. The reciprocal column supplies $5\cdot8^2$.

The minimality assertions are exhaustive computations outside Lean. Running `python3 scripts/projective_span.py` generates 350 primitive cells at 277 offsets and tests every union of two offsets. The [referee](reviews/AllColumns.md) used different enumeration and elimination methods. This concerns a fixed target. The first pair already has $31\mid11+82$ and gives a solution by inspection. This prime does have Type II solutions.

## Why the computation has no arbitrary stopping point

In either row $\gcd(K,t)=1$. Equal divisors give zero. Otherwise order them and divide out their gcd. The product loses a square, the projective comparison persists, and the coprime new divisors satisfy $ab\mid K$ (**normalize**). Write $K=abd$ with $a<b$. The direct row uses precisely $p<4abd<2p$, subject to the congruence.

For the reciprocal row let $kt=b\pm a$, $k>0$. Since $2ad(b-a)\ge2$,
$$
2adkt\le2ad(b+a)\le4abd-2=pt-1.
$$
Thus $2adk<p$ (**bound**). Furthermore
$$
(4adk-p)b=k\pm pa.
$$
The coefficient is positive in the plus case. In the minus case the right side is strictly less than $b$, and equality $4adk=p$ is impossible (**plus**, **minus**). Thus each triple $a,d,k$ determines the sign and at most one $b$. Check both integer divisions and the coprimality condition. The resulting enumeration considers $O(p(1+\log p)^2)$ triples by two harmonic sums. This counts candidates and excludes factorization and elimination costs. The whole program is not verified in Lean.

## Removing prime coordinates without picking a negative orientation

Here is a further paper deduction from the [referee's reciprocal columns](reviews/AllColumns.md#general-relations-for-a-separating-sign). Let $p=4M+1$ be a Mordell prime.

**Every odd divisor $q$ of $p-1$ already has $\nu(q)$ in the original span**, without adjoining anything. Set $b=(p-1)/q$, $t=b-1$. Here $4\mid b$, and the pair $(1,b)$ agrees modulo $t$.

* If $q\equiv1\bmod4$, then $pt+1=(p-q)b$, so $b$ divides the reciprocal row.
* If $q\equiv3\bmod4$, then $p+t=(q+1)b$, so $b$ divides the direct row and $0<t<p$.

Either way we get $\nu(b)$. The same construction at $q=1$ gives $\nu(p-1)$. Adding yields $\nu(q)$. In particular adjoining 2 alone removes all prime factors of $p-1$.

**Extension.** Let $k\mid M$, $k<N$, $q\mid p-k$ and $q\equiv\pm1\bmod4k$. Then $\nu(q)$ is in the span enlarged by primes below $N$. The plus case is the referee's construction. In the minus case put $b=(p-k)/q$. The reciprocal construction with $q=1$ gives $\nu(p-k)$. If $b\le k$, $\nu(b)$ is free. Otherwise take $t=b-k$, so $p+t=(q+1)b$. Now $kb$ divides the direct row and $k\equiv b\bmod t$. The resulting column gives $\nu(b)$ after cancelling $\nu(k)$, and adding $\nu(p-k)$ finishes.

All the columns used for these eliminations have equal orientation. Consequently they cannot generate a negative sign on their own. A test for the next step is to quotient by these columns first, then look for projective comparisons that identify two remaining prime coordinates or an entire residual product. In the example the two direct columns both use 41. Their sum removes it. Independently the plus rule at $k=10$ also removes 41, since $p-10=41\cdot351$ and $41\equiv1\bmod40$. This gives two positive reciprocal cells at offsets 35 and 1439. This suggests treating shared large factors as variables that can be eliminated across offsets.

## Eliminating private primes before combining rows

The [December 12 composite-multiplier paper, §2](https://zenodo.org/records/25137344) uses a gcd identity to prevent the same large square-divisor witness in two different progressions. Applying that calculation to the two row types together gives a restriction on **shared** coordinates. This application and the [Python implementation](../scripts/projective_prune.py) are outside Lean.

Keep the prime $p\equiv1\bmod4$ and the rows above, including $t<p$ on the direct side. Take any finite selection of cells with $3\le t\le Y$. If a prime $q$ occurs in two rows, then $q$ divides both row integers. Thus
$$
4q\mid t-u\quad\text{for two rows of the same type},\qquad
4q\mid tu-1\quad\text{for rows of different types}.
$$
For reciprocal rows, cancel $p$ in $4q\mid p(t-u)$ using $p$ odd and $q\nmid p$. For mixed rows subtract $pu+1$ from $u(p+t)$. This mixed condition matters even at the same offset.

Suppose $4q>Y-3$. No other offset of the same type can share $q$. Across types the only possible partner has offset $u=t^{-1}\bmod4q$, taken in $[1,4q-1]$. Indeed $t$ is a unit modulo $4q$ and the representative is $3\bmod4$, so adding $4q$ would exceed $Y$. When that partner is absent, the coordinate occurs only in the current row. If it is absent from the target as well, a certificate must cancel it **inside this row**.

For each row, simultaneously eliminate all such private coordinates by binary column operations, carrying the full columns along. Keep only the combinations with zero projection on the private coordinates. Echelon pivots have independent projections, so no discarded pivot can contribute to the target. This preserves target membership. In the example with $Y=359$, after adjoining $2,3,5,7$, the number of distinct nonzero columns goes from 64 to 20 while still generating 11. At $Y=355$ it goes from 62 to 18 and 11 is absent. Using the largest offset in the whole example makes this particular height screen ineffective. The identities themselves hold at all heights. See the [review](reviews/ProjectivePrune.md).
