"""Finite controls for research/MovingOffset.md. No analytic estimates here."""

from collections import Counter
from itertools import product
from math import prod

from norm_rotation import divisors_of_square, primes_of
from reserve_cover import divisors, sign


def verify_row():
    p, t = 217849, 19
    assert list(primes_of(p)) == [p] and p % 840 == 289
    assert list(primes_of(t)) == [t] and t % 4 == 3
    assert p + 14 == 27 * 8069 and all(sign(r) == 1 for r in primes_of(p + 14))
    k = (p + t) // 4
    assert 4 * k == p + t and list(primes_of(k)) == [7, 31, 251]
    binary = {d % t for d in divisors(k)}
    assert binary == {1, 4, 7, 8, 9, 10, 12, 13}
    assert binary.isdisjoint({(-k) % t, -1 % t, -pow(4, -1, t) % t})
    square = divisors_of_square(k)
    assert {d % t for d in square} == set(range(1, t))
    d = 7 * 31 * 251**2
    assert d in square and (4 * d + 1) % t == 0
    y, z = (p * k + p * p * d) // t, (p * k + k * k // d) // t
    assert (k, y, z) == (54467, 34147956949925700, 624504300)
    assert 4 * k * y * z == p * (k * y + k * z + y * z)
    print(p, 'offset', t, 'coverage', len(binary), 'to', t - 1, 'triple', k, y, z)


def verify_average(t, n):
    size = t - 1
    words = list(product(range(3), repeat=n))
    missing = collisions = 0
    for labels in product(range(1, t), repeat=n):
        fibers = Counter(prod(x**e for x, e in zip(labels, word)) % t for word in words)
        m = size - len(fibers)
        c = sum(count**2 for count in fibers.values())
        assert 9**n * (size + m) <= size**2 * c
        collisions += c
        missing += m
    assert size * collisions <= size**n * (9**n + 5**n + size * 3**n)
    assert 9**n * missing <= size**(n + 1) * (5**n + size * 3**n)


if __name__ == '__main__':
    verify_row()
    for prime in (3, 7, 11):
        for length in range(4):
            verify_average(prime, length)
