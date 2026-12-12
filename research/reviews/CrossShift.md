# Independent review of cross-shift certificates

**Verdict, December 11, 2026.** I found no gap in the [certificate arguments](../CrossShift.md) or [Lean file](../../ESC/CrossShift.lean). The finite search characterizes solvability for each prime of the form $4M+1$. The example at 2521 excludes exchanging the two indices, including across branches and with different excesses. Other transfers and the original conjecture remain open.

## Comparison with existing work

I checked [Newton, §3.1, equations (3.1)–(3.2)](https://doi.org/10.5281/zenodo.23760689) and the [linsen69 cross-shift archive](https://github.com/linsen69/erdos-straus-cross-shift/tree/988ce4e1df43a880c86da108c748172ec165fb52). Newton’s orientation imposes $d\le M+h$. The local `Cert` permits both orientations. The archive’s transfer of a fixed factor to another progression differs from reversing an ordered pair. I also checked two related uses of 2521. The [KokunoYumeto graph](https://github.com/KokunoYumeto/erdos-straus-foundation/tree/e763be3f19abea9aa857b57cf526c7f2371eef74/research/incoming/es-turn02-shifted-graph-20260918) concerns other local selectors, and [pasky’s AI project](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/data/z45_prime_t1_dual/b1_2521.json) records a restricted divisor test. Neither is needed for the local result.

## Algebra and bounds

Put $p=4M+1$ and $x=M+h$. With positive $h,j,d$ the balance determines the excess uniquely in each branch.

- In Type II cancellation of $p^2$ gives $((4h-1)j-x)k=xj$. Setting $d=(4h-1)j-x$ makes the reconstruction exact because $d\mid j^2$ implies $d\mid xj$. In the converse, $d\mid xj$ implies $d\mid x^2$ and $d\mid pj^2$. The assumptions that $p$ is prime and $p\nmid x$ justify cancelling $p$.
- In Type I the condition $p\nmid xy$ forces $p\mid k+M$ for the last denominator $pk$. This gives $j=(k+M)/p$ and $d=(4h-1)j-h$, so $dy=xk$. The condition $d\mid x^2$ is exactly the needed divisibility, since $k=(4j-1)x-d$ and $\gcd(d,4j-1)=\gcd(j,4j-1)=1$. The two branches use $j$ in different ways.
- The combined result is an existence equivalence. [Completion.lean](../../ESC/Completion.lean) provides a witness with $p/4<x<p/2$, giving $1\le h\le M$. In either branch, $d\mid x^2$ and $3j\le M+h+d$. One can therefore test a finite set without requiring every possible representation to be in the chosen orientation.
- For Type II transposition, divisibility of $x^2$ and the square of either $h$ or $M$ forces divisibility of the remaining square. This gives the exact test $d\mid M^2$. In Type I, the integer $t=(j-h)^2/d$ is positive when $j>h$. The monic quadratic in $j$ has a second positive integral root below $h$, since its value at zero is positive and its value at $h$ is negative. Repeated descent excludes unequal transposed indices.

## Why 2521 has no return

I independently confirmed primality, the residue 1 modulo 840, and the triple $(636,70588,5611746)$. The Lean declaration `no_reverse_2521` permits different excesses and either branch in each direction. Its finite checks cover the unbounded statement for three reasons.

1. In a Type II pair with a reverse, order $h\le j$. The inequality $3h^2\le630+2h$ gives $h\le14$. The exhaustive test of positive $d\le h^2$ is sufficient.
2. Only the diagonal survives Type I descent. Then $2h(2h-1)\le(630+h)^2$ forces $h\le630$.
3. For mixed returns, even an unordered Type II certificate has $h\le630$. Sorting its multipliers $j\le k$ forces $d\le x$, hence $j\le 2x/(4h-1)$. This gives 2,460 candidate pairs. Checking the Type I return at both $j$ and $k$ covers the case in which the original certificate used the larger multiplier. The candidate return imposes its own excess and allows a different divisor.

As a separate check I enumerated divisors of $x^2$ for every $1\le h\le630$, and repeated the enumeration from the two remaining unit fractions using divisors of $(px)^2$. Both gave the same ordered index pairs in this window.

| Branch | Ordered pairs $(h,j)$ |
|---|---|
| Type I | (6,21), (8,4), (22,4), (28,21), (118,7), (396,9) |
| Type II | (6,28), (6,2226), (8,22), (8,319), (14,12), (14,483) |

These yield nine distinct sorted triples. None of the twelve pairs has a return in either branch. In particular I checked the return at $h=2226$ directly, outside the starting window. The following reproduction uses the second enumeration.

```python
from math import isqrt

p, M = 2521, 630
assert all(p % i for i in range(2, isqrt(p) + 1))
I, II, triples = set(), set(), set()
for h in range(1, M + 1):
    x, r = M + h, 4*h - 1
    Q = p*x
    for t in range(1, x+1):
        if x*x % t:
            continue
        for m in {t, x*x // t}:
            for factor in (1, p, p*p):
                v = m*factor
                w = Q*Q // v
                if (Q+v) % r or (Q+w) % r:
                    continue
                y, z = (Q+v)//r, (Q+w)//r
                assert 4*x*y*z == p*(x*y+x*z+y*z)
                triples.add(tuple(sorted((x, y, z))))
                if y % p == 0 and z % p == 0:
                    II.add((h, y//p))
                else:
                    last = y if y % p == 0 else z
                    assert last % p == 0 and (last//p + M) % p == 0
                    I.add((h, (last//p + M)//p))

assert (len(I), len(II), len(triples)) == (6, 6, 9)
for h, j in I | II:
    d = 4*j*h - j - h
    assert d <= 0 or (M+j)**2 % d
    e = d - M
    assert e <= 0 or h*h % e
```

## Independent kernel audit

I compiled fresh copies of Basic, Completion and CrossShift in a temporary tree using Lean 4.36.0, then checked the explicit solution and the equivalent formulation in which each orientation chooses its own divisor. The audit of both reconstruction theorems, both solution bridges, the converse lemmas, both transpose criteria, `Cert.of_failed_transpose`, `reversible_iff`, `ReversibleSearch.sol`, `sol_iff_certificates`, `Cert.offset_le`, `obstruction_2521`, `no_transpose_2521` and `no_reverse_2521` returned only `propext`, `Classical.choice`, and `Quot.sound`. The reviewed SHA-256 prefixes are `f5d517e37e6d` for the Lean module, `99b8f0c13435` for the research note, and `6f1cc4727c41` for Completion.
