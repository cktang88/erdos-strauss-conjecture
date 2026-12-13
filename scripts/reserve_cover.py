"""Reproduce the prime allocation and modulus 56 controls."""
from math import gcd
from norm_rotation import divisors_of_square, negative, primes_of


def divisors(n):
    return [d for d in divisors_of_square(n) if n % d == 0]


def check_reserves():
    for p, k, u, chosen in [(8803369, 28450623, 1, 61), (418849, 7, 3, 24847)]:
        assert list(primes_of(p)) == [p] and not negative(p, k)
        f, m = k*p + u, 4*k*u
        factors = [r for r in primes_of(f) if negative(p, r)]
        assert len(factors) == 2
        hits = [t for t in divisors(f) if (t+p) % m == 0]
        assert not any((t+1) % m == 0 for t in divisors(f))
        assert [r for r in factors if any(f % (r*t) == 0 for t in hits)] == [chosen]
        print(p, 'negative primes', factors, 'reserve', chosen, 'divisors', hits)


def sign(a):
    """Jacobi (-14/a) = (2/a)(a/7) on units modulo 56."""
    assert gcd(a, 56) == 1
    return (1 if a % 8 in (1, 7) else -1) * (1 if a % 7 in (1, 2, 4) else -1)


def allowed(p, f, block):
    forbidden = {-1 % 56, -p % 56, -f % 56, -f*pow(p, -1, 56) % 56}
    return {x for x in range(56) if gcd(x, 56) == 1 and sign(x) < 0
            and all(d*x % 56 not in forbidden for d in divisors(block))}


def check_56():
    for p, k, u, pair in [(9, 14, 1, {29}), (25, 14, 1, {43}),
                          (9, 1, 14, {17, 31}), (25, 1, 14, {33, 47})]:
        f = k*p+u
        assert allowed(p, f, 27) == set()
        assert allowed(p, f, 15) == pair
        if len(pair) == 1:
            assert all(x*x % 56 == 1 for x in pair)
        else:
            assert {15*x % 56 for x in pair} == pair
            assert all(x*y*z % 56 not in pair for x in pair for y in pair for z in pair)
    p, f, a = 9601, 14*9601+1, 45
    assert f == 29*103*a
    h = {x for x in range(56) if gcd(x, 56) == 1 and sign(x) == 1}
    banned = {x for z in (1, p) for r in (29, 103)
              for x in (-z*pow(r, -1, 56) % 56, -r*a*pow(z, -1, 56) % 56)}
    support = {d % 56 for d in divisors(a)}
    assert support <= h and banned <= h
    assert (len(support), len(banned), len(h)) == (6, 8, 12)
    assert sorted(d for d in divisors(f) if (d+p) % 56 == 0) == [87, 927]
    assert not any((d+1) % 56 == 0 for d in divisors(f))
    print('9601 support', sorted(support), 'tests', sorted(banned))
    p = 775681
    assert list(primes_of(p)) == [p] and p % 56 == 25
    f = 14*p+1
    assert f % 27 == 0 and f % 257 == 0 and sign(257) == -1
    assert (27*257)*5 == 34695 and f % 34695 == (34695+p) % 56 == 0
    print(p, 'factor 27 and negative prime 257 force a hit')
    p = 22129
    f = 14*p+1
    assert list(primes_of(p)) == [p] and p % 56 == 9
    assert f == 9*29*1187 and f % 27
    assert [r for r in primes_of(f) if sign(r) < 0] == [29, 1187]
    assert not any(d % 56 in (55, -p % 56) for d in divisors(f))
    for p in (14544721, 4415401):
        assert list(primes_of(p)) == [p] and p % 5 == 1 and p % 56 in (9, 25)
        for f in (14*p+1, p+14):
            assert any(sign(r) == -1 for r in primes_of(f))
            assert not any(d % 56 in (55, -p % 56) for d in divisors(f))
        for f in (7*p+2, 2*p+7):
            assert f % 9 == 0
            assert not any(d % 56 in (55, -p % 56) for d in divisors(f))


def check_forms():
    # A separate control for each linear form and each p mod 56.
    for p, k, u, x, y in [(1201, 1, 14, 23, 7), (7681, 1, 14, 73, 13),
                           (18169, 14, 1, 169, 127), (26161, 14, 1, 601, 19)]:
        f = k*p+u
        assert p % 56 in (9, 25) and list(primes_of(p)) == [p]
        assert f % 27 == 0 and f == x*x+14*y*y and gcd(x, y) == 1
        assert all(sign(r) == 1 for r in primes_of(f))
        assert not any(d % 56 in (55, -p % 56) for d in divisors(f))
        if f % 81:
            if (x-38*y) % 3:
                x = -x
            assert (x-38*y) % 27 == (19*x+7*y) % 27 == 0
            a, b = (19*x+7*y)//27, (x-38*y)//27
            assert 2*a*a+7*b*b == f and gcd(a, b) == 1
            assert 38*a+7*b == 27*x and a-19*b == 27*y
    f = 14*1801+1
    assert f == 15*41**2 and sign(41) == -1
    assert f == (-41)**2+14*41**2 == 2*(-82)**2+7*41**2


if __name__ == '__main__':
    check_reserves()
    check_56()
    check_forms()
