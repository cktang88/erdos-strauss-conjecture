"""A separator for the least nonresidue when direct opposite pairs are removed."""

from projective_span import pairs, spans, square_class
from math import isqrt


def control():
    p = 8761
    assert p % 840 == 361 and all(p % j for j in range(2, isqrt(p)+1))
    assert [i for i in range(2, 20) if pow(i, (p-1)//2, p) == p-1] == [17, 19]
    small = {2, 3, 5, 7, 11, 13}
    support = {17, 103, 677, 773, 1289, 2027, 2551, 3863, 15661, 37619, 56431}
    assert support.isdisjoint(small)
    cells = set(pairs(p))
    retained = {(t, row, a, b) for t, row, a, b in cells
                if row == "reciprocal" or (a-b) % t == 0}
    assert len(cells) == 179 and len(retained) == 169
    columns = [square_class(a*b) for _, _, a, b in retained]
    assert all(len(v & support) % 2 == 0 for v in columns)
    assert sum(17 in v for v in columns) == 10
    assert all(sum(q in v for v in columns) == 1 for q in support - {17})
    assert not spans([v - small for v in columns], {17})
    assert (47, "reciprocal", 9, 38) in retained and square_class(9*38) == {2, 19}
    assert (79, "direct", 1, 1105) in cells-retained and square_class(1105) == {5, 13, 17}
    print("8761. All 169 retained pairs respect the separator. "
          "17 fails, 19 works with small primes, and a removed cell recovers 17.")


if __name__ == "__main__":
    control()
