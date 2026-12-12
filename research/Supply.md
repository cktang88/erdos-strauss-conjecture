# A miss for reusing the supplied primes at other denominators

The [simultaneous Type II test](GlobalII.md) supplies negative prime divisors of $N_i=p+4di^2$ for $0<2i<L$. Can **any** of these primes supply the negative factor in the [ratio test](Coupled.md) at **any** other denominator?

At $p=12721\equiv121\pmod{840}$ the answer is no. Its least positive nonresidue is $d=13$ and the second prime nonresidue is $L=17$. Each of the eight forms has exactly one negative prime factor $q_i$.

| $i$ | $N_i$ | $N_i/q_i$ | $q_i$ |
|---:|---:|---:|---:|
| 1 | 12773 | 53 | 241 |
| 2 | 12929 | 7 | 1847 |
| 3 | 13189 | 121 | 109 |
| 4 | 13553 | 1 | 13553 |
| 5 | 14021 | 7 | 2003 |
| 6 | 14593 | 1 | 14593 |
| 7 | 15269 | 1 | 15269 |
| 8 | 16049 | 11 | 1459 |

None of the eight forms has a divisor $z\equiv-1\pmod{4di}$. More strongly, there are exactly **40** positive solutions up to permutation, and for every denominator $a$ in every solution,
$$
q_i\nmid a,\qquad q_i\nmid 4a-p
\qquad (1\le i\le 8).
$$
Since $q_i\ne p$, none can appear as a factor of a divisor of $pa$ in a successful opposite pair. This also excludes using one of these primes as the offset or as a factor of the offset. The conclusion concerns this fixed $d$ and this index range. The original nonresidue $13$ itself divides $3185$, the first denominator of a solution. Other choices of $d$ and longer ranges remain possible.

## Exhaustion

Sort the denominators $x\le y\le w$. Then $p/4<x\le3p/4$. Put $t=4x-p$, $b=px$. The remaining equation $t/b=1/y+1/w$ gives
$$
D=ty-b>0,\qquad (ty-b)(tw-b)=b^2,\qquad D\le b.
$$
It suffices to enumerate divisors $D$ of $b^2$ up to $b$, test integrality of $y=(D+b)/t$ and $w=(b^2/D+b)/t$, and enforce the ordering. Conversely, expanding the product recovers the equation. The following Python check uses only the standard library. The prime factorization of $b$ is that of $x$ with one copy of $p$ appended since $x<p$.

```python
from math import isqrt

def factors(n):
    out = {}
    for r in range(2, isqrt(n) + 1):
        while n % r == 0:
            out[r] = out.get(r, 0) + 1
            n //= r
        if r*r > n:
            break
    if n > 1:
        out[n] = 1
    return out

def divisors(f, k=1):
    ds = [1]
    for r, e in f.items():
        ds = [a * r**j for a in ds for j in range(k*e+1)]
    return ds

p, d, L = 12721, 13, 17
Q = (241, 1847, 109, 13553, 2003, 14593, 15269, 1459)
def negative(a):
    return pow(a, p//2, p) == p-1

assert factors(p) == {p: 1} and p % 840 == 121
assert [a for a in range(1, L+1) if negative(a)] == [d, L]
assert len(Q) == (L-1)//2
for i, q in enumerate(Q, 1):
    f = factors(p + 4*d*i*i)
    assert [r for r in f if negative(r)] == [q]
    assert all((z+1) % (4*d*i) for z in divisors(f))

sol = set()
for x in range(p//4+1, 3*p//4+1):
    t, b = 4*x-p, p*x
    for D in divisors({**factors(x), p: 1}, 2):
        if D > b or (D+b) % t:
            continue
        y, w = (D+b)//t, (b*b//D+b)//t
        if x <= y <= w:
            assert 4*x*y*w == p*(x*y+x*w+y*w)
            sol.add((x,y,w))
assert len(sol) == 40 and min(sol)[0] == 3185
assert all(a % q and (4*a-p) % q for row in sol for a in row for q in Q)
```

I also checked by direct enumeration without factoring $b$. The range $\max(x,\lfloor b/t\rfloor+1)\le y\le\lfloor 2b/t\rfloor$ follows from $y\le w$ and $ty>b$. Keeping precisely the integral values of $w=by/(ty-b)$ gave the same set of 40 triples. Both checks are finite computations outside Lean.
