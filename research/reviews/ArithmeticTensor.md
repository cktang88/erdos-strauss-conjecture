# Review of marked local divisor tables

I checked [ArithmeticTensor.lean](../../ESC/ArithmeticTensor.lean) at `bc724936560f`, [Tensor.lean](../../ESC/Tensor.lean) at `bad4b694d052` and [the accompanying argument](../ArithmeticTensor.md) at `fd24bafe0974`. No mathematical gap found. Lean 4.36.0 checked all eight new theorems and `Tensor.four` with only subsets of `propext`, `Quot.sound` and `Classical.choice`. The change to `four` only makes the earlier proof public. If the two primes coincide the middle divisor has two labels, which is harmless for the existential statement.

## Algebra and data

The expansion of the weighted sum has a mixed term because the **same** ordered pair must satisfy both local congruences. Coprimality makes simultaneous divisibility equivalent to divisibility by the product. For example repeating a divisor changes the energy but the weights remain nonnegative, so the strict excess still detects existence when both increments are positive. The reverse direction uses the factorization of any divisor of $m^2$ into two divisors of $m$. This does not require the divisors to be coprime or the enumeration to be injective. Vanishing of one weight increment would destroy that test.

I ran the note's SymPy check and independently enumerated divisors by trial division, checking all 576 possible pairs of input permutations for each modulus, with the output labels fixed. In zero-based notation the results were as follows.

| Modulus | Permutations on the two input axes identifying left with right |
|---|---|
| 11 | Both axes use $(0,2,1,3)$, or both use $(1,3,0,2)$ |
| 17 | Both axes use $(0,1,2,3)$ |
| 187 | None |

The first permutation at 11 exchanges the atoms of the divisor lattice. It preserves the unit, the top element, divisibility and complementation $d\mapsto m/d$. The identity at 17 does too. Thus even adjoining that structure to each local table separately would not restore the missing alignment.

The eight labels above are independently checked by the two divisor lists in the note. At 11 the left hits are $(0,1),(1,0),(2,3),(3,2)$ and the right hits are $(0,2),(2,0),(1,3),(3,1)$. At 17 both hit at $(1,1),(2,3),(3,2)$. Hence the simultaneous counts are 2 and 0. With all divisors of $K$ instead of $m$ they are 4 and 0. The first hit also gives $3343+23=18\cdot187$, with $3343\mid63517$. The four initial exclusions in the note are on the $pX_t$ tests. Both examples have $23\mid K_3$ and $23\equiv-1\pmod3$, so neither example passes the full unit-quotient exclusion.

## What the geometric argument permits

The two unmarked global tables have nine output classes each under the fixed common input indexing. The induced bijection on images sends $140$ to $123$ and fixes $1,42,124$. Here $140$ is exactly the target since $4\cdot140+1=3\cdot187$. Extending the bijection to a permutation is legitimate for equal finite dimensions. With nonzero output weights, the two tensors still restrict to one another via an invertible diagonal map and the permutation. This suffices for equality under a restriction-monotone geometric functional at the same placement. The argument does not fix the target covector under this global permutation.

I compared the [adelic norm conventions and comparison theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L325-L435). Over $\mathbb Q(i)$ the unique infinite place has normalized weight one. Every finite maximum norm is one since the integer coefficients include a unit. Thus $\sum_v n_v\log F_v$ is indeed half the logarithm of the energy, which is 100 or 52. This does not identify that logarithmic height with the geometric functional or a local tensor functional. The latter is monotone only for contractions, so arbitrary basis rescalings do not justify the same invariance argument there.

The [arithmetic tensor estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269) is for a product of shared indices with a specified error decomposition. I found no such decomposition asserted here. The [scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24) expressly excludes the four indicated general theorems. The cited transport, period orbit and Mumford–Tate statements concern common embeddings in an ultralimit, a compatibly presented system and an abelian variety respectively. No verification of those external arguments is claimed.
