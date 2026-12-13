# A finite rank test for the complementary divisor

[Two progressions](../ESC/TwoResidues.lean) · [Norm rotations](NormRotation.md) · [Earlier height test](TensorHeight.md)

**Checked specialization.** [PlacePacking](../ESC/PlacePacking.lean) proves the rank-one counting and forcing rules for any supplied modulus with the required square implication, including the squarefree case below. [SmallComplement](../ESC/SmallComplement.lean) proves the prime-removal rule from the [review](reviews/ComponentsTensor.md). The general determinant argument, valuation recipe and sparse variant remain on paper.

Fix a complementary trial divisor $v$. Off-diagonal divisibility at reduced precision can force the *full* diagonal test for at least one row. This works for composite $v$, even when the rows have different missing prime powers. No theorem currently supplies a sufficiently large family of compatible rows at every residual prime.

## The components used

The [rank-under-two-errors proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L516) uses a nonzero minor whose expansion terms must be highly divisible when the approximant has low rank. It assumes a product of shared indices, a dyadic approximant, an error divisible by a positive power of two and a relative Frobenius error below one. Here the useful component is its **minor argument** applied separately at each prime. The divisibility failure on the diagonal will give a *unique* extremal term.

The [adelic comparison theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L419) uses one tensor over a number field with local functionals at all places. Its [height lemma](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L846-L858) would need simultaneous decompositions of powers with a strict geometric gap and a negative weighted sum of error exponents. Divisor choices give neither estimate. We can retain the same rational matrix and row indices at all places, then combine *ranks of actual minors* by a finite count. This use of the two proof ideas is elementary. Neither general theorem is assumed or included among the [family 382 Comparator statements](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24).

## Fix the divisor first

Let $p$ be a Mordell prime and fix $1<v<p$. For each candidate take a prime nonresidue $q_i$, $A_i=4q_i$, and
$$
0<s_i<p,\qquad s_i\mid p^2+A_i v,\qquad
W_i=(s_i+p)/A_i\in\mathbb N,\qquad v\le W_i .
$$
The prime $q_i$ can repeat. It can come from the signed rotations. The input conditions do not test $v\mid W_i^2$. Since $A_i(pW_i+v)=ps_i+p^2+A_i v$ and $s_i$ is coprime to $A_i W_i$, the complementary congruence $s_i\mid pW_i+v$ holds. Thus $v\mid W_i^2$ suffices by [TwoResidues.flip](../ESC/TwoResidues.lean) with $r=W_i^2/v$ and the [reflected decoder](../ESC/ReflectMark.lean).

Write $v=\prod\ell^{e_\ell}$ and put
$$
m=\prod_{\ell\mid v}\ell^{2\lceil e_\ell/2\rceil-1},\qquad b=\omega(v).
$$
For every $W$, $m\mid W^2$ iff $v\mid W^2$. Each positive even exponent can be reduced by one because a square has even valuations. Reducing the resulting odd exponent any further would change the diagonal condition in general.

**Forcing criterion.** Among $k$ such rows with $m\mid W_iW_j$ for all $i\ne j$, at least $k-b$ rows solve. In particular $k>b$ suffices. This uses ordinary integer products at distinct indices.

Consider $T_{ij}=W_iW_j/m$, a rational rank-one matrix. More generally for a rational matrix of rank at most $R$ whose off-diagonal entries are integral, at each prime $\ell$ at most $R$ diagonal entries are nonintegral there. In fact take the principal submatrix on those diagonal positions. Its diagonal term in the determinant has strictly smaller valuation than any other permutation term, since every moved index replaces a negative valuation by a nonnegative one. Hence the minor is nonzero. Apply this to $T$ at the $b$ primes dividing $m$. The union of the exceptional indices has size at most $b$. Every remaining diagonal is integral and therefore passes at the original precision.

**Sparse version.** Draw an edge when $m\mid W_iW_j$. Any set of failed rows can be colored with $b$ colors, assigning to each the prime at which its diagonal fails. Indeed two rows failing at the same prime cannot be adjacent by the two-row minor argument. Consequently a graph of chromatic number greater than $b$ forces a solution. If $L$ unordered pairs lack an edge and $f$ rows fail, Cauchy–Schwarz on the color-class sizes gives $f^2\le b(f+2L)$. This uses the same indices in every local test and tolerates some missing comparisons. For instance $k(k-b)>2bL$ suffices.

## Sharp example on the least nonresidue

Take $p=98641\equiv361\pmod{840}$, $q=17$ its least nonresidue and $v=36$. Then $m=6$, $b=2$. Factoring
$$
p^2+68v=9730049329=7\cdot11\cdot13\cdot23\cdot31\cdot13633
$$
gives precisely three short divisors $s\equiv-p\bmod68$.

| $s$ | $W$ | $W^2\bmod36$ | Failed prime |
|---:|---:|---:|---|
| 299 | 1455 | 9 | 2 |
| 4991 | 1524 | 0 | none |
| 95431 | 2854 | 28 | 3 |

In table order the three products at distinct indices give residues $0,6,12$ modulo 36. All are divisible by 6. The rank test forces one success and exactly one occurs. The first and last rows alone attain the failure threshold. With $W=1524$, $r=64516$, one has $68r+1=4991\cdot879$. This prime has a Type II hit at index 2 with fixed divisor 76. The example tests the mechanism before imposing full exclusion.

The converse fails. For the [control at 21079081](NormRotation.md), $q=73$, $v=27$,
$$p^2+292v=5\cdot107\cdot7457\cdot111374411.$$
Only $s=107$ is eligible, and $W=72189$ passes. Here $b=k=1$, so the criterion alone cannot replace the direct divisor check.

~~~python
from sympy import divisors, isprime
from itertools import combinations

def check(p, q, v, m):
    assert isprime(p) and isprime(q) and pow(q, p//2, p) == p-1
    A = 4*q
    rows = [(s, (p+s)//A) for s in divisors(p*p+A*v)
            if s < p and (p+s)%A == 0 and v <= (p+s)//A]
    assert all(x*y % m == 0 for (_,x),(_,y) in combinations(rows, 2))
    return [(s,w,w*w%v) for s,w in rows]

assert check(98641,17,36,6) == [(299,1455,9),(4991,1524,0),(95431,2854,28)]
assert check(21079081,73,27,27) == [(107,72189,0)]
~~~

## Construction to attempt

For $v=(ab)^2$ with distinct primes $a,b$, one needs just three rows with $ab\mid W_iW_j$ at distinct indices. Here $a,b$ are independent of the rotation slopes. One way to build the graph is to choose factors of the norms $p^2+4q_i(ab)^2$ in the prescribed classes modulo $4q_i$, with at least two of the three satisfying the finer class modulo $4q_i a$ and at least two satisfying the class modulo $4q_i b$. The sets may differ. No individual row must be prescribed at both levels before constructing the families. The outstanding difficulty is realizing these local counts with actual divisors for the **same** family. The rank test supplies no lower bound on them.

## Source refresh

The December 13 scan checked [OpenAI's release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), [arXiv](https://arxiv.org/abs/2611.14167v2), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/2262b40fa6), [Pasky](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a) and the [notebook search](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). OpenAlex was rate limited. An adjacent [AI tensor collection](https://github.com/shuiyue-cmyk/arithmetic-tensor-geometry/tree/dde37465a1237bb8988acda339ee6d5a61c9e18b) has a [transfer interface](https://github.com/shuiyue-cmyk/arithmetic-tensor-geometry/blob/dde37465a1237bb8988acda339ee6d5a61c9e18b/papers/07-number-field-transfer/README.md) explicitly requiring spectral estimates as inputs. No external Lean code or conditional transfer claim is used here.
