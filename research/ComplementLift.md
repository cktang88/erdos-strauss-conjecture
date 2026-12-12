# Checking inverse lifts without factoring

December 12, 2026 UTC. [Lean proofs](../ESC/ComplementLift.lean) · [Inverse criterion](../ESC/Inverse.lean) · [Independent check of the criterion](reviews/Inverse.md)

For $g>0$, choose either $z=r$ or $z=t$ from the inverse criterion. Thus $rt=4gc+1$ and $c<\min(r,t)$. **A positive lift in direction $z$ exists exactly when**
$$
11\le d\le\left\lfloor\frac{g}{c+z}\right\rfloor,\qquad
d\mid g,\qquad d\equiv-4g^2\pmod z
$$
for some $d$. Indeed the original conditions are $a=c+kz$, $k\ge1$, $a\mid g$, $11a\le g$. With $d=g/a$ the bounds correspond. Both $d$ and $c$ are units modulo $z$ since $z\mid4gc+1$. Thus $a\equiv c$ iff $d\equiv g c^{-1}\equiv-4g^2$ modulo $z$. A lift automatically forces $22c<g$ since $a\ge c+z>2c$. The unlifted branch $c\mid g$ remains separate.

Lean proves `complement_iff`, `hit_iff_complement` and `complement_unique`. The last says there is at most one candidate before the divisibility check whenever $g\le z^2$, since then the interval lies in $[1,z]$. All three use only standard axioms. The complexity analysis and counts below are on paper and in Python.

## Split at the square root

Put $H=\lfloor\sqrt g\rfloor$. Test the complementary progression for $d\le H$. When $d>H$, test the original progression with $a\le\lfloor g/\max(11,H+1)\rfloor\le H$. This partitions every eligible pair $ad=g$.

```python
from math import isqrt

def lift(g, c, z):
    h, limit = isqrt(g), g//(c+z)
    if limit < 11:
        return None
    for d in range(11 + (-4*g*g-11) % z, min(h, limit)+1, z):
        if g % d == 0:
            return g//d
    for a in range(c+z, g//max(11, h+1)+1, z):
        if g % a == 0:
            return a
    return None
```

On the [four-offset sample](reviews/Inverse.md) below $10^8$, scanning until the first hit at each prime visited 1,559,017 moduli. After direct misses, 29,179 passed $22c<g$. Trying $z=r$ then $t$ with the code above took 4,519 divisibility tests on $d$ and 8,665 on $a$. The respective loops found 17 and one first hits. Counts exclude direct tests, inverse computations and interval checks.

## Total work at a prime

Let $p\equiv1\pmod4$ be prime and $1\le G\le\lfloor p/2\rfloor$. The split loops take at most one initial test each plus $O(\sqrt G/z)$ further tests at each $g\le G$. For fixed $z<4G$, an occurrence as $r$ requires $4g\mid p+z$ and an occurrence as $t$ requires $4g\mid pz+1$. So the total number of further tests is bounded by
$$
O\!\left(\sqrt G\sum_{1\le z<4G}\frac{\tau(p+z)+\tau(pz+1)}{z}\right)
=O_\varepsilon(\sqrt G\,p^\varepsilon)
$$
for every fixed $\varepsilon>0$. Both arguments of the divisor function are $O(p^2)$. For each $\delta>0$, the bound $\tau(n)\ll_\delta n^\delta$ follows by multiplying $b+1\le 2^b\le q^{\delta b}$ over prime powers $q^b$ with $q^\delta\ge2$. Each of the finitely many smaller primes contributes at most a constant factor since $(b+1)q^{-\delta b}$ is bounded. Use this bound with exponent $\varepsilon/4$ and absorb the harmonic logarithm into the remaining $p^{\varepsilon/2}$. This bound is uniform in $G$.

One may also compute all inverses through $G$ in $O(G)$ arithmetic operations. Set $I[1]=1$ and for $2\le g\le G$ put
$$
I[g]= -\lfloor p/g\rfloor\,I[p\bmod g]\pmod p.
$$
The remainder is positive and smaller than $g$. Multiplying the division identity by the inverse of the remainder proves the recurrence. Compute $h$ as the least positive residue of $I[g]\,(3p+1)/4$ modulo $p$, since $(3p+1)/4$ inverts 4. Then $t=(4gh-1)/p$ is integral with $0<t<4g$ and $pt\equiv-1\pmod{4g}$. Compute $r=(-p)\bmod 4g$, $c=(rt-1)/(4g)$, and update $H$ by incrementing at successive perfect squares.

At $G=\lfloor p/2\rfloor$, taking $\varepsilon=1/4$ gives **$O(p)$ arithmetic operations and $O(p)$ words of storage** for deciding `Inverse.Hit`. This counts multiplication, division with remainder and array access on $O(\log p)$-bit integers as constant cost. Intermediates can reach order $p^2$. Bit complexity, storage in bits and practical memory limits require separate accounting. The computation excludes primality and the residual and Type II tests. Equivalence to solvability uses the assumptions of `Inverse.exact_test`. A linear bound in the numerical input remains exponential in its bit length and gives no lower bound on the number of hits.

I refreshed [Dahan](https://arxiv.org/abs/2611.08717), [Trybushnyi](https://arxiv.org/abs/2611.14167v2), [Pasky's inverse memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md), [Adeel's Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/6c7e053153ba8e71600b82f01b77ad9830844cfa) and the [covering notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). Pasky's inverse question concerns structure under failure of a family of divisor tests. Here the inverses are ordinary modular inverses.
