# Fixed length and the failure of cyclic shifts

[Lean check](../ESC/Continuant.lean) · [Unit quotient](One.md)

There are infinitely many primes $p\equiv1\pmod{840}$ with a unit-quotient hit for which **no nontrivial cyclic shift preserves the numerator**, at any hit, in either the three-digit minus expansion or the canonical five-digit regular expansion. All five regular digits are positive on this family. In fact the construction gives $\gg X/(\log X)^{3/2}$ such primes below $X$. The prime $583801$ also passes the four initial filters and defeats the noncanonical six-digit rotations.

This blocks obtaining a hit by cyclically rearranging a different word for the same numerator in those formats. It leaves open whether every prime $p\equiv1\pmod4$ admits a hit. The infinite family is in a Mordell class. The four-offset assertion concerns the explicit example.

## Positive regular digits

For a hit $p=urt-u-r$ with $u>0$ and $r,t\equiv3\pmod4$, $r,t>0$, we have
$$
\frac{p}{rt-1}
=u-\frac{1}{t-1/r}
=[u-1;1,t-2,1,r-1].
$$
Here $rt-1$ and $p$ are coprime since $p\equiv-r\pmod{rt-1}$. Thus the **exact** regular numerator is $p$. The initial digit is allowed to be zero and the last digit is at least two. Conversely the numerator of $[a;1,b,1,c]$ with $a,b,c\ge0$, $b\equiv1$, $c\equiv2\pmod4$ gives a hit by $u=a+1,t=b+2,r=c+1$. This is `regular_iff` for $p\equiv1\pmod4$.

Write $K$ for the top left entry of the product of the matrices $\left(\begin{smallmatrix}d&1\\1&0\end{smallmatrix}\right)$ with digits $d$ in order. Rotation preserves the trace, while the numerator $K$ can change. A short expansion with the same digits in some cyclic order would help only if the numerator stayed fixed.

## The three minus digits

The minus numerator is the determinant of the symmetric tridiagonal matrix with diagonal $(u,t,r)$ and adjacent entries 1. Rotation to $(t,r,u)$ preserves it exactly when $r=t$. Rotation to $(r,u,t)$ preserves it exactly when $u=t$. Either equality gives a reversal, and the rotated triple need not itself satisfy the required congruences.

For $p\equiv1\pmod8$ either equality forces
$$p=v(t^2-1)-t,\qquad t\equiv7\pmod8,\qquad (t-1)/2\mid p+1.$$
Indeed $t^2\equiv1\pmod8$ and $p+1=(t-1)(v(t+1)-1)$. So $p+1$ has an odd divisor congruent to 3 modulo 4. This is impossible if $p+1=x^2+y^2$ with $\gcd(x,y)=1$, since any prime factor congruent to 3 modulo 4 would divide both $x,y$. Lean checks this implication in `no_rotation`. The same primitive representation forces $u>1$ at **every** hit, since $u=1$ would give $r\mid p+1$. Thus no leading zero is needed here.

## Counting regular rotations

Let $W=(u-1,1,t-2,1,r-1)$ and shift left by $j$ digits. Multiplication gives the following exact differences from $p$.

| $j$ | $K(\operatorname{rot}_j W)-p$ |
|---:|---|
| 1 | $2-(r-1)(t-1)$ |
| 2 | $t-1-r(u-1)$ |
| 3 | $t-1-u(r-1)$ |
| 4 | $2-(u-1)(t-1)$ |

The first never vanishes. The last requires $u=2,t=3$, hence $p=5r-2\equiv3\pmod5$, excluded by $p\equiv1\pmod{840}$. Either middle equality implies $t\ge ur/2$. In row 2 use $u\ge2$ because $t>1$, and in row 3 use $r\ge3$. Since
$$ p=urt\left(1-\frac1{rt}-\frac1{ut}\right)\ge\tfrac59 urt,$$
we have $ur\le\sqrt{18X/5}$ if $p\le X$. For each $u,r$ each equality fixes $t$. Summing $O(\sqrt X/u)$ over $u\ll\sqrt X$ leaves $O(\sqrt X\log X)$ possible inputs.

## A simultaneous obstruction with a positive hit

Apply [Fuchs, Hsu, Rickards, Schindler and Stange, Theorem 1.1(2)](https://arxiv.org/html/2504.20289v1) to $f=x^2+y^2$, $A=-1$, $B=1$, $\bar m=2415=105\cdot23$, $\ell=1786$. The form is primitive positive definite with $a=1$, discriminant $-4\not\equiv5\pmod8$. The modulus is odd and coprime to $2DB$, and both $\ell$ and $\ell+1$ are coprime to it. The theorem supplies
$$\gg X/(\log X)^{3/2}$$
primes $p\le X$ with $p+1$ a primitive sum of two squares and $p\equiv1\pmod{105}$, $p\equiv-31\pmod{23}$. Since $p$ is odd, the two squares must both be odd by primitivity. Thus $p\equiv1\pmod8$ and $p\equiv1\pmod{840}$. The second congruence guarantees the hit
$$r=31,\qquad t=3,\qquad u=(p+31)/92.$$
The minus obstruction applies to the entire family. Removing the $O(\sqrt X\log X)$ possible regular exceptions leaves the asserted lower bound. This argument uses the cited theorem on paper. [Casafranca's fixed-shift application](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L118-L140) suggested this choice of method.

## A prime surviving the early filters

At $p=583801$, $p+1=151^2+749^2$ primitively. Lean checks the hit $(u,t,r)=(6346,3,31)$ and rules out all minus rotations. The following independent Python check also tests the two regular expansions of each fraction, including the alternative obtained by splitting the last digit. In the scan $z=rt-1=4g<2p$, so $r$ is the least positive residue of $-p$ modulo $z$.

```python
from math import isqrt

def K(word):
    a, b = 1, 0
    for digit in word:
        a, b = digit*a+b, a
    return a

p = 583801
assert p % 840 == 1 and all(p % q for q in range(2, isqrt(p)+1))
for q in (3,7,11,15):
    x = (p+q)//4
    ds = [d for d in range(1,x+1) if x % d == 0]
    assert all((x+a*b)%q and (4*a*b+1)%q for a in ds for b in ds)
hits = []
for z in range(4, 2*p, 4):
    r = -p % z
    t, rem = divmod(z+1, r)
    if rem:
        continue
    u = (p+r)//z
    assert u > 1 and t % 4 == r % 4 == 3
    hits.append((u,t,r))
    W = [u-1,1,t-2,1,r-1]
    for word in (W, W[:-1]+[r-2,1]):
        assert K(word) == p
        assert all(K(word[j:]+word[:j]) != p for j in range(1,len(word)))
assert hits == [(6346,3,31),(21,335,83),(8,3,25383),(4,495,295),(4,15,9895)]
```

## Scope of the source search

I checked arXiv, bibliographic search and GitHub for fixed-length continuants, prescribed denominators, Zaremba, Lean developments and notebooks. [Bourgain–Kontorovich](https://arxiv.org/abs/1107.3776) obtain a density-one result for bounded digits with variable length. [The Lean powers-of-seven project](https://github.com/mathdiscoveries/zaremba-powers-of-7/tree/c376a90eb02daf3b6c24be2a9ca8262ff6d71f86) treats specified powers and a digit bound. [The Erdős–Straus notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) concerns a numerical sieve. None of these supplies the required five-digit pattern at a fixed prime. The underlying unit-quotient polynomial is [Elsholtz–Tao, Remark 2.5](https://arxiv.org/pdf/1107.1010v6#page=13).
