# Marking the local outputs still loses the pairing

[Lean proofs](../ESC/ArithmeticTensor.lean) · [Earlier unmarked example](Tensor.md) · [Exact score](Mixing.md)

Suppose $pt+1=4qm$, $t=ab$ with $\gcd(a,b)=1$, and $d_i$ enumerate the positive divisors of $m$. A successful ordered pair $(i,j)$ has $t\mid4d_i d_j+1$. For each modulus $s$ form the entire table $d_i d_j\bmod s$, retaining the labels of all outputs, including the target. Write $C_s$ for the number of ordered pairs meeting the target modulo $s$.

**Even the two complete marked tables, known separately up to input permutation, can give the wrong answer if the identifications of the input indices are discarded.** This strengthens the earlier obstruction using only counts. The example also explains exactly which term a coefficient-height estimate must detect.

## Two rows at $t=187=11\cdot17$, $q=23$

| $p$ | $m$ | Divisors modulo 11 | Same order modulo 17 | $C_{187}$ |
|---|---|---|---|---:|
| 31249 | $19\cdot3343$ | 1, 8, 10, 3 | 1, 2, 11, 5 | 2 |
| 1251721 | $461\cdot5519$ | 1, 10, 8, 3 | 1, 2, 11, 5 | 0 |

In each case the entries are ordered as $1,x,y,xy$. Modulo 11 interchange the two middle input labels on both axes. Modulo 17 take the identity. Each relabeling identifies every entry, with the output coordinate fixed. In particular, any rule that only uses the two separate isomorphism classes still fails after arbitrary local output weightings or separate tensor powers. The two identifications do not agree. For the first prime the common targets are $(2,3),(3,2)$ with zero-based indices, giving $D=3343\cdot63517$ in [Mixing](Mixing.md). Both rows have $C_{11}=4,C_{17}=3$.

There is also a global limitation for a geometric functional monotone under tensor restriction. The theorem `same_outputs` checks that the equality relation on all 16 products modulo 187 is the same. This gives a bijection on the images that extends to an output permutation. Any nonzero weights applied to each output coordinate are invertible diagonal changes of basis. Hence a geometric functional on the **weighted tensor alone** has the same value on both examples. This argument allows moving the global target. A distinguished covector carried along with the tensor, or a functional sensitive to metric distortion under basis changes, need not be invariant.

## The mixed term in the height

Take the incidence tensor $[z=d_i d_j\bmod t]$. Multiply each output by 2 if it meets the target modulo $a$ and by 3 if it meets it modulo $b$, applying both factors when appropriate. The squared Euclidean coefficient norm is
$$E=N+3C_a+8C_b+24C_{ab},\qquad N=\#\{(i,j)\}.$$
Indeed each nonzero entry contributes $(1+3I)(1+8J)$ for the two local indicators. The theorem `identity` allows arbitrary nonnegative squared-weight increments $A,B$ in place of 3 and 8. For positive increments `excess` proves that exceeding $N+AC_a+BC_b$ is equivalent to nonvanishing of the exact character sum. Repetitions in a divisor enumeration do not affect the equivalence.

For both examples the entry from $1\cdot1$ has coefficient one, so the maximum coefficient norm at every finite place is one. Over $\mathbb Q(i)$ with the manuscript's normalized absolute values the resulting logarithmic coefficient height is $\tfrac12\log E$. The two energies are 100 and 52. A lower bound greater than $\tfrac12\log52$ would thus distinguish these rows. The adelic comparison alone gives no such strict bound here. Computing the exact mixed term by enumerating pairs would already decide the original test. The next useful estimate would have to keep the **common input labels** when bounding the joint norm.

## Verification boundary

Lean checks the prime inputs, row equations, divisor lists, separate relabelings, global equality pattern, counts, scores and energy identity. The height interpretation and consequences for geometric functionals above are on paper. Separate finite checks below verify the negative character of 23, both size cutoffs and all four early exclusions. They also confirm that even allowing all divisors of $K=qm$ changes neither yes/no answer at 187. Neither example is claimed to satisfy the full remaining hypotheses.

```python
from sympy import divisors, factorint, isprime
for p, hit in [(31249, True), (1251721, False)]:
    assert isprime(p) and pow(23, p//2, p) == p-1
    K = (187*p+1)//4
    assert max(44*max(factorint(K))**2, 11*187**2) < p**2
    assert all(d%187 != 186 for d in divisors(K))
    assert any((4*d+1)%187 == 0 for d in divisors(K*K)) == hit
    for t in [3,7,11,15]:
        S = {d%t for d in divisors(p*((p+t)//4))}
        assert all(-x%t not in S for x in S)
```

## Four manuscripts in OpenAI family 382

I examined the December 11 TeX sources at the [December 12 merge](https://github.com/openai/math/pull/8). The [formalization scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) explicitly excludes all four general results below from the Comparator statements. No external proof or new hypothesis is used locally.

* [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269) treats products of shared labels with dyadic approximants, divisible errors and small relative norm errors. Applying that theorem directly would require a construction producing the shared labels from a missing divisor target with the specified errors.
* [Adelic comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L319-L435) uses Euclidean norms at infinity and maximum norms at finite places over a totally imaginary number field. Its [arithmetic transport theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13949-L13973) matches a bounded list of tests at common embeddings in an ultralimit under Hodge and height assumptions. A shared choice is precisely what the separate CRT measurements here lose.
* [Monodromy and period relations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3210-L3225) extends polynomial relations at an inverse comparison matrix to its connected dyadic monodromy orbit for compatibly presented systems.
* [Mumford–Tate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L102-L115) identifies the connected algebraic monodromy group for an abelian variety over a number field at each prime. The rational table entries require no transcendence input, and we have no period system whose orbit forces a missing entry.

I also checked [Hilbert tensor prices](https://github.com/abenenson/hilbert-tensor-prices/tree/1d0d15fbad86700257519a134a261528da0f14e1), [Pasky's AI campaign](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [the updated Mordell project](https://github.com/Adeel-19U/erdos-straus-lean/tree/458825f5ba4b2e49dffd6f73a727881cb69e3c6e), [the search notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and the [arXiv exceptional-set result](https://arxiv.org/abs/2611.14167v2). None of the inspected statements provided a pointwise joint-norm lower bound.
