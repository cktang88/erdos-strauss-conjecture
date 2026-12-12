# Negative prime factors on a reciprocal progression

[Lean proofs](../ESC/SecondPrime.lean) · [Two rows](../ESC/Negative.lean) · [Earlier supply argument](GlobalII.md)

Let $p\equiv1\pmod4$ be prime, $\ell$ its least quadratic nonresidue and $q$ any prime with $J(q,p)=-1$. The least nonresidue is prime by multiplicativity. Set
$$
t_0=(-p)^{-1}\bmod 4q,\qquad m_0=\frac{pt_0+1}{4q},\qquad
t_j=t_0+4qj,\quad m_j=m_0+pj,\quad K_t=\frac{pt+1}{4}.
$$
Take the least positive inverse. Then $t_j\equiv3\pmod4$ and $K_{t_j}=q m_j$.

**Every choice of one negative prime factor of $m_j$ per index gives distinct primes on any $\ell$ consecutive indices.** This alone does not force a hit on those rows, even after repeatedly moving to all smaller rows sharing a negative factor.

## Separation and the exact descent test

As $4qm_j\equiv1\pmod p$, $J(m_j,p)=-1$. Some prime $r\mid m_j$ therefore has $J(r,p)=-1$. If the same $r$ occurs at $i<j$ it divides $p(j-i)$ and is coprime to $p$, so $j-i\ge r\ge\ell$. This proves the assertion for arbitrary choices. The spacing is sharp for a given factor because $r\mid m_{j+r}$. The factor can equal the original $q$. In fact exactly one index modulo $q$ has $q\mid m_j$. For $q=\ell$ at least $\ell-1$ of the selected primes are different from $q$.

In [SecondPrime.lean](../ESC/SecondPrime.lean) `supply`, `period`, `separated` and `injective` use the defining identity and a lower bound for negative primes. For $j<\ell$, writing $m_j=rh$ gives $0<h<p$ and $J(h,p)=1$ by `remainder`, since $m_0<p$ and $j<r$. The same row has
$$pt_j+1=4r(qh).$$
Consequently its index in the progression with seed $r$ is $\lfloor qh/p\rfloor$. Indeed the remainder $b=qh\bmod p$ is nonzero, and $4rb-1$ is a positive multiple of $p$ smaller than $4rp$. In particular the least row for $r$ equals $t_j$ precisely when $qh<p$ (`same_row`). Otherwise it is strictly smaller. When $q=\ell$ the new index is at most $j$ since $r\ge q$, even if the actual offset stays fixed.

## All decreasing moves can fail

Take $p=1998049$, which survives the four initial offsets. Then $q=\ell=17$, $t_0=27$, $m_0=793343$. Start with all 17 rows $t=27+68j$ for $0\le j<17$. From any reached $t$ allow **every** smaller positive $t'$ with $t'\equiv t\pmod{4d}$ for **any** divisor $d\mid K_t$ of negative character. This includes composite $d$. The same $d$ divides $K_{t'}$.

Closing under these moves adds exactly $291$ and $79$, both accessible from $503$ through $d=53$. At all 19 offsets there is no pair of positive divisors $a,b$ with $t\mid a+b$ in either $K_t$ or $p(p+t)/4$. Thus even allowing all pairs, rather than specifying which negative factor to use, misses throughout this decreasing search. The numerical claims here are checked below in Python with SymPy.

An increase changes the outcome. Move from $503$ to $715$ by adding $4\cdot53$, then to $131$ by subtracting $2\cdot4\cdot73$. Both shared primes have negative character. At $131$, $K_t=65436105$ has opposite divisors $21,42685$ with product dividing $K_t$. This example leaves unrestricted moves and other seed choices open.

```python
from sympy import divisors, isprime

p = 1998049
def neg(d):
    return pow(d, p//2, p) == p-1

def K(t):
    return (p*t+1)//4

def misses(n, t):
    S = {a % t for a in divisors(n)}
    return not any(-b % t in S for b in S)

assert isprime(p) and p % 840 in (1,121,169,289,361,529)
assert next(a for a in range(2,p) if neg(a)) == 17
assert pow(-p,-1,68) == 27 and K(27)//17 == 793343
assert all(misses(p*((p+t)//4), t) for t in (3,7,11,15))
start = {27+68*j for j in range(17)}
todo, seen = start.copy(), set()
while todo:
    t = todo.pop()
    seen.add(t)
    assert misses(K(t), t) and misses(p*((p+t)//4), t)
    for d in divisors(K(t)):
        if 4*d < t and neg(d):
            todo.update(range(t-4*d, 0, -4*d))
    todo -= seen
assert seen == start | {291,79}
for t, d, u in [(503,53,715),(715,73,131)]:
    assert isprime(d) and neg(d) and (u-t)%(4*d) == K(t)%d == K(u)%d == 0
assert K(131) == 65436105 and K(131) % (21*42685) == (21+42685)%131 == 0
```

## Comparison

I checked DataCite and GitHub for nonresidue factors and adjacent Lean work. [Kastoris](https://doi.org/10.5281/zenodo.24695011) studies common factors in representations, [Newton](https://doi.org/10.5281/zenodo.23760689) studies cross-shift constraints, and [Liu](https://doi.org/10.5281/zenodo.24885114) counts exceptional indices for a fixed polynomial. [Murakami's depth project](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c) and [Hughes's Type II work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) address related search restrictions. The separation above is for a linear progression at one input. No assumptions about prime gaps or the distribution of quadratic nonresidues are needed.
