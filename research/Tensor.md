# What tensor geometry can see in a divisor table

[Lean example](../ESC/Tensor.lean) · [CRT theorem](../ESC/Fiber.lean) · [Mathematical review](reviews/Tensor.md) · [Computational review](reviews/Fiber.md)

## Takeaway from the November 24 release

OpenAI's [family 379](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#november-24-2026) assigns prices to tensors with indices placed at sites. The [paper's introduction and first theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L11-L57) describe a spectral point monotone under local linear maps. For a diagonal tensor sharing a label with $n$ possible values, the Euclidean price is the mean width of the sites times $\log_2 n$. The [Lean scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) specifies finite-dimensional Euclidean spaces. We inspected the source, including [SpectralFlatLaw](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L104). No external proofs were imported or rebuilt.

We tested the following direct application. Put $pt+1=4qm$ and enumerate the positive divisors $d_i$ of $m$. Form the tensor
$$
T_m(i,j,z)=[d_i d_j\equiv z\pmod t].
$$
The [character test](Mixing.md) needs a nonzero entry at the **specific output** $z=-4^{-1}\bmod t$. For the two rows below, every spectral point gives the same value at fixed sites. Their answers differ. This rules out deciding that test from the spectral values of this unmarked tensor alone. The conclusion also holds for any tensor power, since local basis permutations can be applied in both directions to every copy. This inference uses only the definition of a spectral point and is on paper.

## An exact obstruction

Take $t=115=5\cdot23$, $q=167$. The two primes both lie in class 169 modulo 840.

| $p$ | $m$ | Ordered divisors of $m$ modulo 115 | Pairs at 5 | Pairs at 23 | Pairs at 115 |
|---:|---:|---|---:|---:|---:|
| 4169929 | $19\cdot37783$ | $1,19,63,47$ | 4 | 4 | 2 |
| 4871329 | $49331\cdot17$ | $1,111,17,47$ | 4 | 4 | 0 |

The [Lean proof](../ESC/Tensor.lean) checks primality, the two row equations, exhaustiveness of both lists, the ordered counts, and unequal vanishing behavior of the character sums. The [independent arithmetic checks](reviews/Tensor.md) verify that 167 is a nonresidue for each $p$ and both primes pass all four initial offset filters. Neither is an example of complete Type II failure.

For an output $z$, multiply it by 24 modulo 115 if $z^{11}\equiv-1\pmod{23}$, and otherwise leave it alone. This permutation fixes the common residues of $q$ and $m$ and exchanges the target 86 with 109. It is multiplicative on units. The Lean proof checks involutivity on **all** outputs and entrywise equality after this permutation. On the first row $D=37783\cdot717877$ works. The same two ordered positions survive both local tests. On the second row the two sets of local matches are disjoint. A miss here concerns this row and reserved factor only.

## Keeping the output fixed

The [sunflower paper's equality filters](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/plane.tex#L11-L43) suggest preserving the labels to be compared. The deduction here uses elementary arithmetic. Write $t=ab$ with $\gcd(a,b)=1$. For each $c$ modulo $a$ keep the two sets
$$
U_c=\{u\bmod b:u\mid m,\ u\equiv c\bmod a\},\qquad
V_c=\{-qv\bmod b:v\mid m,\ -qv\equiv c\bmod a\}.
$$
**Fiber.overlap** proves that the character sum is nonzero exactly when $U_c\cap V_c$ is nonempty for some $c$. Indeed a common residue gives $t\mid u+qv$, so $D=u(m/v)$ works. The converse follows from [Mixing.target](../ESC/Mixing.lean). All entries are units. **Fiber.capacity** bounds $|U_c|+|V_c|\le\varphi(b)$ separately for every $c$ when there is no hit. **Fiber.solve** turns any two certified subsets violating this bound into a solution.

For $p=1201,t=159,q=11,m=4340$ use $a=53,b=3,c=5$. Divisors 5 and 217 contribute both units to $U_c$, and 14 gives a member of $V_c$. The full $qm$ has only 44 distinct divisor residues among 104 units. The Lean proof uses the smaller certificate. The actual sum is $5+11\cdot14=159$.

## How far strict capacity goes

With $q=1$ the test allows all divisors of $K=(pt+1)/4$. This maximizes both sets for a fixed row and split, since $u$ and $qv$ always divide $K$. Taking $a=1$ recovers whole-row density. Taking $b=1$ simply tests exact intersection and is excluded from the estimates below.

Run `python3 scripts/fiber.py`. Among the [1,732 four-offset survivors below $10^7$](Encounter.md), take $19\le t\le199$, $t\equiv3\pmod4$. Retain rows passing both [size cutoffs](Encounter.md) and having no divisor of $K$ congruent to $-1$ modulo $t$. These are local restrictions. All 1,732 primes have Type II solutions.

| Test | Rows | Distinct inputs |
|---|---:|---:|
| Retained | 44,357 | 1,732 |
| Exact hit | 6,191 | 1,698 |
| Strict whole-row density | 1,700 | 1,126 |
| Strict capacity for some coprime $a,b>1$ | 1,483 | 1,035 |
| Either sufficient test | 2,277 | 1,309 |

This adds 577 rows and 183 inputs to whole-row density. Among 3,043 hits admitting a proper coprime split, 1,560 escape both sufficient tests.

**There is also a complete obstruction at a solvable prime.** Run `python3 scripts/fiber_limit.py`. At $p=14401$, exhaustive enumeration of the 26 sorted triples gives exactly ten possible reciprocal offsets
$$
11,39,191,527,759,1223,1407,3327,12911,38175.
$$
Any reciprocal hit gives a triple with denominator $pK$ by the [two-divisor construction](Avoid.md). Thus checking every denominator in every sorted triple covers all offsets, with no cutoff. The script verifies a hit at each of the ten and tests every coprime split with $b>1$, including $a=1$. No strict inequality holds. By the containment argument this also excludes every reserved factor $q\mid K$. This computation is outside Lean. The example precludes using strict capacity alone as a universal reciprocal argument on four-offset survivors. The stronger hypotheses of [the open problem](Encounter.md) remain essential to investigate.
