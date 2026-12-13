"""Exact binary span of the projective pairs. See research/AllColumns.md."""

from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt


def pairs(p):
    """Generate the primitive pairs in increasing order a < b within a cell."""
    assert p > 1 and p % 4 == 1
    for a in range(1, (p + 1)//2):
        for d in range(1, (p-1)//(2*a) + 1):
            for b in range(max(a+1, p//(4*a*d)+1), (p-1)//(2*a*d)+1):
                t = 4*a*b*d-p
                if gcd(a, b) == 1 and ((b+a) % t == 0 or (b-a) % t == 0):
                    yield t, "direct", a, b
            for k in range(1, (p-1)//(2*a*d) + 1):
                e = 4*a*d*k-p
                sign = 1 if e > 0 else -1
                b, rem = divmod(k+sign*p*a, e)
                if rem or b <= a or gcd(a, b) != 1:
                    continue
                t, rem = divmod(b+sign*a, k)
                if rem == 0:
                    assert t > 0 and 4*a*b*d == p*t+1
                    yield t, "reciprocal", a, b


def square_class(x):
    """Odd valuations, represented as a set of primes."""
    assert x > 0
    result = set()
    d = 2
    while d*d <= x:
        while x % d == 0:
            x //= d
            result ^= {d}
        d += 1
    if x > 1:
        result.add(x)
    return frozenset(result)


def reduce_column(column, pivots):
    while column and max(column) in pivots:
        column ^= pivots[max(column)]
    return column


def spans(columns, target):
    pivots = {}
    for column in columns:
        remainder = reduce_column(column, pivots)
        if remainder:
            pivots[max(remainder)] = remainder
    return not reduce_column(target, pivots)


def control():
    p = 14401
    assert all(p % i for i in range(2, isqrt(p)+1))
    assert p % 840 == 121
    n = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    assert n == 11
    target = frozenset([n])
    cells = set(pairs(p))
    per_offset = defaultdict(set)
    for t, row, a, b in cells:
        column = square_class(a*b)
        per_offset[t].add(column)
    assert len(cells) == 350 and len(per_offset) == 277
    for columns in per_offset.values():
        projected = (frozenset(q for q in col if q >= n) for col in columns)
        assert not spans(projected, target)
    assert all(not spans(c | d, target) for c, d in combinations(per_offset.values(), 2))
    assert spans(per_offset[31] | per_offset[359] | {frozenset([5])}, target)
    all_columns = set.union(*per_offset.values())
    assert target not in all_columns
    assert all((col ^ target) not in all_columns for col in all_columns)
    witnesses = {(31, "direct", 11, 82), (319, "reciprocal", 1, 320),
                 (359, "direct", 10, 369)}
    assert witnesses <= cells
    assert 11*82 * 320 * 10*369 == n * 9840**2
    assert spans(all_columns, target)
    print(f"p={p}, N={n}. {len(cells)} pairs across {len(per_offset)} offsets. "
          "No single offset spans N even with all smaller primes. "
          "With no free primes, three offsets and three pairs are necessary and sufficient.")


if __name__ == "__main__":
    control()
