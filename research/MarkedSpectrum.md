# Keeping the determinant in every tensor factor

[Lean proofs](../ESC/MarkedSpectrum.lean) · [Remainder pairs](RemainderPair.md) · [Earlier separate output tests](ArithmeticTensor.md)

Fix $p,c>0$. On any finite row and column sets use the tensor
$$
T_c=\sum_{a,b:\,ab-(p\bmod a)b-(p\bmod b)a=c}
e_a\otimes e_b\otimes e_{z(a,b)},\qquad
z(a,b)=\lfloor p/a\rfloor+\lfloor p/b\rfloor+1 .
$$
The needed restriction on the third site keeps $4c\mid z$. In a power of length $N$ consider instead the coordinate projection retaining words with
$$
(4c)^N\mid\prod_i z_i .
$$
This keeps the determinant exactly in **every** factor, the original input indices, and the total valuation test at every prime on the **same** word. All allowed output words remain distinct. We can even ask that the product equal $(4cd)^N$ for one prescribed $d$. Does a nonzero projected power give a marked pair at $c$?

**Yes for $c=2^k$.** For a prime $q$, if $(q^j)^N$ divides a product of $N>0$ integers, one factor is divisible by $q^j$. Apply this with $q=2,j=k+2$. Theorems **extract** and **solve** check the inference through to a solution in Lean. For any fixed $c$ another sufficient condition is that each $z_i$ is already divisible by $c$. Apply the same argument to $z_i/c$ with threshold 4. This last deduction also works with different $c_i$ and the corresponding product threshold $\prod_i 4c_i$.

**No in general, even at full asymptotic rate on an actual subtable.** Take the Mordell prime $p=3529$, $c=10$, $d=2$. The following pairs are coprime and both pass $4\mid z$.

| $a$ | $b$ | $p\bmod a$ | $p\bmod b$ | determinant | $z$ |
|---:|---:|---:|---:|---:|---:|
| 59 | 843 | 48 | 157 | 10 | 64 |
| 39 | 371 | 19 | 190 | 10 | 100 |

The crossed signed determinants are $-7129,10737$, so these two rows and two columns give exactly a diagonal tensor of size two. The natural-number gap truncates the negative entry to zero. In degree $2n$, the exact equality
$$
\prod_i z_i=80^{2n}
$$
holds precisely for the $\binom{2n}{n}$ words using each quotient $n$ times, since $64\cdot100=80^2$ and $64\ne100$. The projection still gives a diagonal tensor, now of this size. For **every** normalized spectral point $F$, the value on a size-$m$ diagonal is $m$ by additivity. Since
$$
\frac{2^{2n}}{2n+1}\le\binom{2n}{n}\le 2^{2n},
$$
the $2n$-th root of the projected value tends to 2, the full value on the original two-edge block. The ratio before roots is only polynomially small. This argument uses no output permutation and no inference from separate local optima.

Yet **miss** proves $40\nmid z(a,b)$ for every pair of determinant 10 at this prime, over **all** positive indices. To check exhaustiveness assume $a\le b$ and $z=40d$. Then
$$
40da\le2p+a,\qquad 39da\le 2p,\qquad (40da-p)b=pa+10 .
$$
Thus $da\le180$. A kernel computation checks the failed divisibility for every $a,d$ in that triangle. No bound on $b$ is imposed. Lean also checks the prime, class, control entries, crossed gaps, coprimality, product identity for all $n$ and a **QuickII** hit at $M=882,i=5,r=25$. The example disproves extraction at the chosen determinant under the stated tensor tests. It does not meet the Type II failure hypothesis.

## Exact scope of the obstruction

On a fixed nonempty finite support assign to each edge the vector
$$
v(z)=(v_\ell(z)-v_\ell(4c))_{\ell\mid 4c,\ \ell\text{ prime}}.
$$
Some positive-length word passes product divisibility exactly when the convex hull of these vectors intersects the nonnegative orthant. Indeed the frequencies of a word are rational convex weights. Conversely the feasible weights form a rational polytope, so any feasible instance has a rational point and clearing denominators gives a word. A strict separating functional in the disjoint case has nonnegative coefficients and negative value on every edge, by compactness and the unbounded positive coordinate rays. In the example the two vectors at $(2,5)$ are $(3,-1)$ and $(-1,1)$. Their midpoint is feasible despite neither edge being marked.

For a prescribed $d$, **simultaneously** requiring $\prod z_i=(4cd)^N$ and $\sum z_i\le N(4cd)$ would force $z_i=4cd$ in every coordinate by equality in AM–GM. Controlling these statistics on different words fails even on this block. Five copies of 64 and four of 100 have mean 80, whereas equal multiplicities give geometric mean 80. Both word lengths can be made 18 by repetition. Thus these tests leave a concrete arithmetic task, producing a word with simultaneous constraints or proving that one prime-power threshold suffices at a determinant attained under Type II failure. No existence result follows from the spectral rate here.

## Source and verification boundary

For the December 12 Chicago refresh I checked OpenAI's [November and December history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), the [Euclidean prices definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L11-L46), the [arithmetic tensor manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) and [Lean scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L22-L24). The general arithmetic tensor bounds are outside those Comparator statements. I compared [Christandl–Vrana–Zuiddam](https://arxiv.org/abs/1709.07851), [Hilbert tensor prices in Lean](https://github.com/abenenson/hilbert-tensor-prices), [Track A](https://github.com/xapqrt/erdos-tracka), [Adeel's Lean work](https://github.com/Adeel-19U/erdos-straus-lean), [Pasky's AI campaign](https://github.com/pasky/erdos-straus) and the [solver notebook project](https://github.com/Tne-max/erdos-straus-solver). No external theorem or code is imported. The projection, convexity and asymptotic arguments above are on paper. The six public arithmetic declarations use only standard Lean axioms.
