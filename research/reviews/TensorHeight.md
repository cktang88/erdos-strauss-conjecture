# Referee check of the pivot and path test

**Pass with a scope clarification.** I replayed [TensorHeight.lean](../../ESC/TensorHeight.lean), SHA-256 prefix `a363a3c6e381`. The seven public theorems use subsets of `propext`, `Classical.choice`, `Quot.sound`. The [paper](../TensorHeight.md) controls test whether a hit is forced **among the listed candidates**. They cannot disprove a shorter implication to the bare Lean conclusion `Match p`, since the fourth candidate already proves `Match 1129`.

## Algebra

The signed determinant expands to $ab-a r_b-b r_a$. Its minor through a common pivot is the negative product of the two side factors as stated. On a retained pair this minor is congruent to $P(C-k)$. The unit condition on $P$ is essential to remove it. The natural subtraction in the remainder test is exact whenever $C=k>0$. No zero index can yield a positive signed determinant.

The product argument actually needs only **one** cross divisible by $N$ to obtain divisibility of the error product by $N$. The shared `Block` structure assumes both, which is sufficient. For the prime-power disjunction, both crosses supply $\ell^{2n}$ in the minor product. This forces at least one minor divisible by $\ell^n$ without claiming an identical choice at every prime.

At a miss, neither side vanishes and their valuations sum to less than $n$. For an edge $i\to j$, subtracting the inequality at $j$ gives $\nu_i>\nu_j$. The Lean proof lists edges in reverse order and grows the guaranteed divisibility on the row side from $1$ to $\ell^n$. A cycle can be traversed repeatedly. The pairwise condition for more than $n$ retained labels is a corollary by pigeonhole. The path itself does not demand all pairwise edges. Neither statement produces candidates meeting the height and quotient bounds.

## Independent controls

I recomputed the matrices from integer remainders, the quotient sums, the two side factors and the cross divisibilities.

* For 1129 the four row valuations at 2 are $0,1,2,3$. The four column valuations are $2,1,0,8$. The diagonal minors modulo 8 are $4,4,4,0$. All pivot tests hold, the first three rows have the claimed path, and none passes its quotient test at the actual determinant. The fourth row has determinant one and quotient sum 44.
* At 1801 the pivot residues are 1 for both moduli. The signed matrices agree entry by entry. Both cross minors vanish modulo the relevant modulus. The diagonal residues of the minors are $3,5$ modulo 15 and $0,2$ modulo 8 respectively. The product in the first case is exactly 15. In the second case the first absolute error is exactly 8. Neither control meets the corresponding strict height bound.
* The initial primes are 289 and 121 modulo 840. For each table I checked coprimality with 840 times the product of all row and column indices and all positive entries of the matrix. A step by this product fixes all remainders and shifts each relevant quotient sum by a multiple of both the target modulus $4k$ and the actual positive determinant times four. Thus Dirichlet gives the asserted prime progressions. The quotient sums themselves need not stay fixed.

## External scope

I checked the [OpenAI preprint theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269), its [base-two convention](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L616) and the [Comparator exclusions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24). The spectral estimate requires a product of shared indices and an entrywise dyadic and divisible decomposition with the indicated small-error inequality. The local argument uses only the rank-one minor factorization. No external certification or transfer of the spectral bound is needed for it.
