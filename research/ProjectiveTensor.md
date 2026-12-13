# A fixed square class from unoriented divisor pairs

[Lean](../ESC/ProjectiveTensor.lean) · [Shared signs](SharedLabel.md) · [The least nonresidue as a coefficient](Remaining.md)

For a prime $p\equiv1\bmod4$, fix a quadratic nonresidue $N$ **before** constructing the arrays. Use either $4K=p+t$ with $0<t<p$ or $4K=pt+1$ with $t>0$. Form the incidence array

$$
U_{(t,K),a,b}=[a,b\mid K]\,[\min(a\bmod t,(-a)\bmod t)=\min(b\bmod t,(-b)\bmod t)].
$$

This compares residues up to a single sign even at composite $t$. At each occupied cell put the column $\nu(ab)$, the vector of prime exponents modulo two. Use **the same prime indices** at every row. No cell orientation, Jacobi bit of a cell, or signed count enters the construction.

**Sufficient test.** If $\nu(N)$ is in the binary column span, then $\operatorname{Sol}(p)$. One can take $N$ squarefree. For nonsquarefree $N$ use its squarefree part in the test and in Lean. Indeed a span certificate gives

$$
\prod_{i\in I} a_i b_i=N u^2
$$

for squarefree $N$, with no requirement that different cells spend disjoint divisors. If there were no solution, each occupied cell would have $a_i\equiv b_i\bmod t_i$. Sign transfer gives $J(a_i b_i,p)=1$ and their product contradicts $J(N,p)=-1$. **force** proves this implication for arbitrary finite index sets with the displayed product identity. The proofs of the two applications check the actual identities. All five theorems use only standard Lean axioms.

This contraction of the shared labels detects a violation without having to specify which entry violates the sign rule. It does not give a large diagonal restriction of the tensor in [the spectral test](reviews/SharedLabel.md). If the target is allowed to vary after checking cell signs, the test becomes tautological. A negative cell product itself would suffice.

## A mixed construction

At $7257721$, [the previous search](Remaining.md) excluded $37$, the least nonresidue, as a prescribed squarefree coefficient of the tight Type I witness. **mixed** checks a different use of exactly this $N$.

| $t$ | $K$ | $a$ | $b$ |
|---:|---:|---:|---:|
| 167 | 1814472 | 11 | 41238 |
| 719 | 1304575350 | 89 | 977210 |
| 167 | 1814472 | 79 | 88 |
| 51 | 1814443 | 3293 | 29 |
| 719 | 1304575350 | 65 | 15034 |

The product is $37\cdot26301282716280^2$. The row at 719 is reciprocal. The others are direct. The prime has a Type II witness at index 15. This is a test of construction after the first fourteen misses only.

To reproduce the selection, run through $t=19,23,\dots$, direct then reciprocal. Skip rows with a divisor congruent to $-1$, and omit columns equal to $\nu(37)$. List the divisor pairs in the order of Python's `itertools.combinations(divisors(prime_factors(K)),2)` using [these functions](../scripts/cosets.py). Keep occupied cells, inserting each column into a binary echelon basis with the largest prime as pivot. Carry along the generating cell set by symmetric difference. Reduce $\nu(37)$ against the basis until it is eliminated. This selection inspects only the projective congruence for each pair. The optional row exclusion uses an individual residue.

## Three columns on a single row

Take $t=359$, $N=729300$ and $p+359=4Nm$ with $p>359$. Now $J(N,p)=J(N,359)=-1$ by transfer. **progression** uses the full $N$ in the identity
$$
(1100\cdot13260)(11050\cdot1716)(1950\cdot48620)=N\cdot189618000^2 .
$$
The pairs are occupied on every such row. This includes all primes $2916841\bmod20420400$ by direct substitution. The progression is reduced, and its primes are $361\bmod840$.

At $p=2916841$ the [nontrivial coset tests](Cosets.md) fail on the divisor support of $N$ at 359. Here $K=N$ is a direct row. Even one or two columns of the full array at this row cannot generate $\nu(N)$. The finite checks below are outside Lean.

~~~python
# Run with PYTHONPATH=scripts
from itertools import combinations
from cosets import certificate, prime_factors
from fiber import divisors

def v(x):
    return frozenset(q for q,e in prime_factors(x).items() if e%2)

p, t, N = 2916841, 359, 729300
assert prime_factors(p) == {p:1} and p+t == 4*N
D = divisors(prime_factors(N))
S = {d%t for d in D}
assert len(S) == 132 and certificate(S,t) is None
C = {v(a)^v(b) for a,b in combinations(D,2) if pow(a,2,t)==pow(b,2,t)}
assert v(N) not in C and all(v(N)^c not in C for c in C)
~~~

## What remains

If $\nu(N)$ is absent from the span, binary duality supplies a completely multiplicative sign on integers with value $-1$ at $N$ that agrees at both ends of every occupied cell. For a finite array this is elementary Gaussian elimination, extending the resulting prime assignment arbitrarily outside the array and target. For $N$ the least nonresidue, an even stronger test appends all columns $\nu(d)$ for $1\le d<N$, since their Jacobi signs are positive. Try to eliminate the resulting multiplicative assignment by descending in its first negative prime. There is no argument yet that a general residual prime supplies enough projective relations. Choosing $N$ independently is a genuine extra requirement.

The construction takes its common indices from the [arithmetic tensor geometry paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269). It uses elementary binary algebra. The December 13 scan included [Hilbert tensor prices](https://github.com/abenenson/hilbert-tensor-prices/tree/1d0d15fbad86700257519a134a261528da0f14e1), [AI-assisted exterior-power tensors](https://github.com/shuiyue-cmyk/lean-matroid-exterior-power-rank/tree/98c1d6a2958dd4b2732f8a25c14c8f4323017a97), [Adeel's Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/91ef9392639e68c097af2cf242dca29322aa7443), [Type II depth](https://github.com/planicrand/erdos-straus-depth-lean/tree/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8), [the solver notebook repository](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420), [symmetric subrank](https://arxiv.org/abs/2104.01130v2) and [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2). The inspected results gave no pointwise span theorem.
