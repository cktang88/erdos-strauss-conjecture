# A shared Jacobi sign and a three-site projection

[Lean arithmetic](../ESC/SharedLabel.lean) · [Remainder criterion](RemainderPair.md) · [Why independent relabelings fail](ArithmeticTensor.md)

**Result.** The same sign must work on every occurrence of an integer across the two types of divisor rows if $p$ has no solution. This gives a determinant test, a cycle test and a modular identity for a three-way array in Lean. Applying OpenAI's modular cost bound to that identity gives an additional sufficient condition on paper. The outstanding task is to construct a qualifying array at an arbitrary remaining prime.

## A common label across different moduli

Assume $p$ is prime, $p\equiv1\bmod4$. Use any positive $t$ with either
$$
pt+1=4K \qquad\text{or}\qquad p+t=4K,\quad t<p
$$
where the inequality applies only to the second form. For every $d\mid K$,
$$
J(d,t)=J(d,p)\in\{-1,1\}.
$$
For the first form $J(d,pt)=1$ since $pt\equiv-1\bmod4d$. For the second use the [sign transfer](../ESC/Remaining.lean) at $p+t$. Both work at even $d$ and composite $t$. In either row, if $r,s\mid K$ and $t\mid r+s$, a solution follows by [Fiber.score_iff](../ESC/Fiber.lean) and [Mixing.solve](../ESC/Mixing.lean), or [Rav's construction](../ESC/Mordell.lean), respectively.

A link $x\to y$ with weight $e$ supplies one row and multipliers $u,v$ with
$$
xu,yv\mid K,\qquad xu\equiv\pm yv\bmod t,\qquad J(u,p)=eJ(v,p).
$$
Keep both orientations in the test. Under failure of solvability, the negative orientation is impossible, and the positive one gives
$$
s_y=e s_x,\qquad s_x=J(x,p).
$$
This forces consistency on a whole diagram with **one sign per integer**, even if the modulus, row type and multipliers change at every edge. In particular, if the targets are a permutation of the sources, the product of weights must be one. An odd cycle of negative links suffices to solve $p$.

For a weighted sum of links form two integer matrices. Each link $j\to i$ with coefficient $c$ contributes $c$ to $A_{ij}$ and $ec$ to $B_{ij}$. Equal-label identity terms are allowed. For labels prime to $p$, the diagonal matrix $D$ of the signs is invertible. Under failure $DA=BD$. Thus **det_force** only needs a change in determinant. These are instances of cancellation at a shared index. See also [Harary's balance theorem](https://doi.org/10.1307/mmj/1028989917) for the general signed graph principle.

At $p=2636929$ the [previous coset tests](Cosets.md) all miss on the retained rows. The following triangle is checked by **control**. In every row $K=(pt+1)/4$ and $e=-1$.

| $x$ | $y$ | $t$ | $u$ | $v$ | $xu,yv$ modulo $t$ |
|---:|---:|---:|---:|---:|---|
| 1 | 2 | 103 | 719 | 1 | 101, 2 |
| 2 | 19 | 175 | 1517969 | 2 | 38, 38 |
| 19 | 1 | 251 | 138235 | 1 | 1, 1 |

With coefficient 1, $A$ is a three-cycle permutation and $B=-A$, so the determinants are $1,-1$. Inspecting the orientations directly also works. The first link supplies $a=719,b=2$ with $103\mid721$ and $ab\mid K$. The prime has Type II solutions as well. This checks joint consistency on real data and gives no reason that such a cycle must occur universally.

## From the arithmetic to a tensor

Choose three finite lists of positive labels $x_i,y_j,z_k$. At a cell $(i,j,k)$ allow an arbitrary finite list of links from $x_i y_j z_k$ to 1, including the empty list. Let $U_{ijk}$ count the links and $N_{ijk}$ count the negative weights. Both arrays retain the three indices. Let $\lambda(x)$ be 1 when $J(x,p)=-1$ and 0 otherwise.

Under failure of solvability, **SharedLabel.modular** proves the cellwise identity
$$
N_{ijk}\equiv U_{ijk}\big(\lambda(x_i)+\lambda(y_j)+\lambda(z_k)\big)\pmod 2.
$$
The common signs come from ordinary integer divisors. In a full table with one link at every cell, a nonzero mixed difference modulo two in a single two-dimensional face forces a solution, by **face**. This elementary implication is independent of any tensor preprint.

## A paper application of arithmetic tensor geometry

Use the [December 12 edition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) of [Arithmetic tensor geometry, planar theorem and lower bound per copy](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L304). This step relies on the stated theorem in the paper. [Family 382's Lean scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) does not include its general tensor bounds. The local Lean project introduces no axiom for this step.

Place the three sites on a unit equilateral triangle, with half-perimeter $\Delta=3/2$. Let $Y$ be a product of shared indices on these sites with weighted length $w(Y)$ in bits. Assume

1. $U$ has an integer lift $\widetilde U$ modulo two which is a sum of local restrictions of wire products with respective weighted lengths $w_1,\ldots,w_r$ over the complex numbers.
2. Three local integer matrices send $N$ to $Y$ modulo two. These can be rectangular. No division by two is allowed in this restriction.

Then the following strict inequality forces a solution:
$$
2^{w(Y)/\Delta}>3\sum_{j=1}^{r}2^{w_j/\Delta}.
$$

Indeed, otherwise take the three restrictions of $\widetilde U$ obtained by multiplying one leg by its diagonal matrix of $\lambda$ bits. Add them, then apply the given three local integer matrices. The result $Z$ is integral and $Z\equiv Y\bmod2$ by the checked modular identity. For every planar spectral functional the value before taking the logarithm is at most $3\sum_j2^{w_j/\Delta}$ by local restriction and direct-sum additivity. Apply the paper's two-error theorem to $Y^{\otimes n}$ and $Z^{\otimes n}$, taking $G=Y^{\otimes n}-Z^{\otimes n}$ entrywise even, $L=0$, $b=0$, $q=1$. Hence $\alpha=\beta=0$. The additive $\Delta\log_2 3$ disappears after dividing by $n$ and passing to the limit. This forces the opposite weak inequality. In particular a single common label of size $m$ has $2^{w(Y)/\Delta}=m$.

**Improvement from independent review.** Write $C=\sum_j2^{w_j/\Delta}$. The [interpolation proof](reviews/SharedLabel.md) improves the sufficient test to
$$
2^{w(Y)/\Delta}>2C .
$$
It extracts the three terms together as the linear coefficient of a degree-three tensor polynomial. Interpolating the powers of a difference quotient uses $2n+1$ evaluations, each costing at most $(2C)^n$ before taking logs. The exact integer coefficient still enters the modular theorem. The review gives a three-label example at $t=255$ satisfying this strict version where the previous threshold was an equality.

One can also allow cells of unknown orientation. If at most $h$ cells contain a negative orientation, the modular identity holds off those cells. After the three local maps, add at most $h$ simple tensors to correct the exceptional bits. In the interpolation proof add that same fixed correction to the difference quotient at each evaluation. Its degree stays at most two, and the cost per copy is at most $2C+h$. Thus a larger value of $2^{w(Y)/\Delta}$ forces more than $h$ exceptional cells. Distinct cells can encode the same solution.

This criterion retains signs **before** passing to characteristic two. Reducing the signed and unsigned counts themselves modulo two gives identical tensors. Taking the negative counts first avoids that loss.


## An explicit four-label restriction

Set $t=4095=2^{12}-1$. Consider primes $p\equiv1\bmod840$ for which $K=(pt+1)/4$ is divisible by $2^{19}\cdot2047$. These include $p=4507496878081$. The resulting reduced progression $450734592001\bmod450751365120$ gives infinitely many such primes by Dirichlet.

Use $I=\{0,1,3,4\}$ and labels $x_i=2^i$, $y_j=2^j$, $z_k=2^{11-2k}$. Their product $d$ divides $K$. Choose the least positive integer $v$ congruent to $\pm d$ modulo $t$. For $s=(i+j+11-2k)\bmod12$, it equals $2^s$ if $s<11$ and 2047 if $s=11$. Thus $v$ is always a divisor of $K$ and $(u,v)=(1,v)$ supplies a link from $d$ to 1. Since $J(2,t)=1$ and $2047\equiv-2^{11}\bmod t$, the weight is negative exactly at $s=11$. The relation $i+j\equiv2k\bmod12$ on $I$ holds precisely when $i=j=k$. In particular $N$ is the four-label diagonal. The count $U$ is all ones, a simple tensor costing zero bits. Identity maps suffice and $4>3$.

The paper criterion therefore forces a solution on this progression. It is a deliberately constructed check of the hypotheses. The elementary face theorem also suffices, and $2047+2048=t$ already exhibits opposite divisors directly. There is no assertion that the spectral proof is necessary in this example. The example uses no assumption of Type II failure.

~~~python
from itertools import product
from math import gcd
from sympy import isprime, jacobi_symbol
p, t = 4507496878081, 4095
r, M = 450734592001, 450751365120
assert isprime(p) and p % M == r and gcd(r, M) == 1
assert r % 840 == 1 and M % 840 == 0
assert (r*t+1) % (2**21*2047) == M*t % (2**21*2047) == 0
K = (p*t+1)//4
for i, j, k in product([0,1,3,4], repeat=3):
    d = 2**(i+j+11-2*k)
    v = min(d % t, (-d) % t)
    assert K % d == K % v == 0
    assert (jacobi_symbol(v, p) == -1) == (i == j == k)
~~~

## The remaining obligation

For a prime still under consideration, construct projected blocks with a low-cost lift for $U$ and a sufficiently large shared restriction of $N$, **without selecting a known opposite pair first**. A different route is to prove that every signing compatible with one set of rows contradicts another. Neither follows just from the existence of a tensor price. Any universal construction must address the [counterexample to the aggregate valuation test](MarkedSpectrum.md) and the [cyclic examples at finite places](AdelicPair.md).
