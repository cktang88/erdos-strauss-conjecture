"""Exact checks of fixed multiplicity obstructions. Python 3, stdlib only."""

from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def square_divisors(n):
    """Divisors of n² by trial division of n."""
    ds = [1]
    factor = 2
    while factor * factor <= n:
        exp = 0
        while n % factor == 0:
            exp += 1
            n //= factor
        if exp:
            ds = [d * factor**j for d in ds for j in range(2 * exp + 1)]
        factor += 1
    if n > 1:
        ds = [d * t for d in ds for t in (1, n, n*n)]
    return ds


def triples(p, numerator):
    """All sorted representations of numerator/p. Assumes p prime, numerator > 3."""
    assert prime(p) and numerator > 3
    for x in range(p // numerator + 1, 3 * p // numerator + 1):
        t, b = numerator*x - p, p*x
        # x < p, so p is a fresh prime in b.
        for f in square_divisors(x):
            for power in (1, p, p*p):
                d = f * power
                if d > b or (b+d) % t:
                    continue
                e = b*b // d
                if (b+e) % t:
                    continue
                y, z = (b+d) // t, (b+e) // t
                if x <= y <= z:
                    assert numerator*x*y*z == p*(x*y + y*z + z*x)
                    yield (x, y, z)


def short(p, q, exponent):
    """All short rows at the prescribed prime and exponent."""
    hits = set()
    for w in range(p // (4*q) + 1, p // (2*q) + 1):
        s = 4*q*w - p
        for r in square_divisors(w):
            for branch, k in (("direct", p), ("reflected", 1)):
                if (4*q**exponent*r + k) % s == 0:
                    hits.add((branch, w, r, s))
    return hits


def supplier_mask(p, q):
    """Independent classification by divisibility of the three denominators."""
    mask = set()
    for triple in triples(p, 4):
        marked = [d for d in triple if d % p == 0]
        other = [d for d in triple if d % p]
        assert len(marked) in (1, 2)
        branch, special = (("reflected", marked[0]) if len(marked) == 1
                           else ("direct", other[0]))
        if special % q:
            continue
        shared = all(d % q == 0 for d in triple)
        if shared:
            mask.add((branch, 1))
        if not shared or special % (q*q) == 0:
            mask.add((branch, 2))
    return mask


def check(p, q):
    assert prime(p) and p % 840 in (1, 121, 169, 289, 361, 529)
    assert next(a for a in range(2, p) if pow(a, p//2, p) == p-1) == q
    mask = supplier_mask(p, q)
    assert bool(list(triples(p, 4*q))) == any(e == 1 for _, e in mask)
    assert {branch for branch, *_ in short(p, q, 1)} == {
        branch for branch, e in mask if e == 1
    }
    print(p, q, sorted(mask))
    return mask


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so certificate assertions are checked")
    assert check(2521, 11) == {("direct", 1), ("reflected", 1)}
    assert check(120121, 19) == {("direct", 2), ("reflected", 2)}
    assert check(196081, 11) == {("reflected", 2)}
    assert short(196081, 11, 2) == {
        ("reflected", 4459, 91, 115),
        ("reflected", 4463, 4463, 291),
        ("reflected", 4640, 185600, 8079),
    }
