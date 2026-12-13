"""Check two sharp windows of primitive slopes. Requires SymPy."""
from math import gcd

from sympy import divisors, isprime

from probe import divisors_of_square, early


def fixed_rows(p):
    """Return every 4h-1 recovered from the exact fixed denominator test."""
    M = p//4
    for j in range(1, M+1):
        for r in divisors_of_square(M+j):
            h, rem = divmod(M+j+r, 4*j-1)
            if not rem:
                assert h > 0 and h*h % r == 0 and (p+4*r) % (4*h-1) == 0
                yield 4*h-1


def check(p, q, A, pairs):
    levels = []
    for a, u in pairs:
        assert 0 < a <= A and 0 < 22*a*u < p and gcd(a, u) == 1
        assert pow(u, p//2, p) == p-1
        assert (a*p+u) % q == 0
        assert all((s+1) % (4*a*u) for s in divisors(a*p+u))
        levels.append(A*A*u//a)
    assert all(v-u >= q for u, v in zip(levels, levels[1:]))
    assert len(pairs) == 1 + (levels[-1]-levels[0])//q
    print('A, levels, capacity', A, levels, len(pairs))


if __name__ == '__main__':
    p, q = 104161, 19
    assert isprime(p) and isprime(q) and pow(q, p//2, p) == p-1
    assert p % 840 in (1, 121, 169, 289, 361, 529)
    assert not early(p) and all((4*r+1) % 15 for r in divisors_of_square((p+15)//4))
    labels = list(fixed_rows(p))
    assert labels and all(z % q for z in labels)
    print('Number of fixed certificates, largest label', len(labels), max(labels))
    check(p, q, 1, [(1, 2581+19*i) for i in range(7)])
    check(p, q, 7, [(7, 264), (6, 229), (5, 194)])
