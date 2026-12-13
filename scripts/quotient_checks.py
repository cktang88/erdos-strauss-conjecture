"""Reproduce the December 13 quotient controls with Python integers."""
from itertools import permutations
from math import gcd

from least_supplier import prime, triples
from norm_rotation import divisors_of_square, negative, primes_of
from reserve_cover import divisors


def returns(p, t):
    k, c = (p + t) // 4, -p % t
    assert prime(p) and negative(p, t) and 4*k == p+t
    d = {x % t for x in divisors(k)}
    a = {2*x % t for x in divisors(k) if not negative(p, x)}
    assert not d.intersection(-x % t for x in d)
    actual = {x % t for x in divisors_of_square(k)}
    phi = sum(gcd(x, t) == 1 for x in range(t))
    assert len(d) == 2*len(a)

    def rank(i):
        return sum(pow(c, i, t)*pow(x, -1, t) % t in a for x in a)

    s = sum(c*x % t in a for x in a)
    assert rank(1) == 0 and (s > 0) == (-pow(4, -1, t) % t in actual)
    r = {x for x in d if p*x % t in d}
    f = {x for x in d if -p*p*x % t in d}
    assert len(f) == rank(-1) + rank(3)
    assert len(r) == rank(0) + rank(2)
    for m in range(1, phi + 1):
        assert rank(1-2*m) + rank(1+2*m) <= (2*m-1)*(phi//2-2*len(a)) + 4*m*s

    if t == 115:
        assert a == {2, 27} or a == {2, 62}
        assert all(rank(i) == 0 for i in range(phi)) and len(actual) == 9
        assert pow(c, 11, t) == 1 and c != 1 and s == (p == 179089)
    if p == 4201:
        assert 4*s == len(f) + len(d) - phi//2 == 4
    if p == 570649:
        assert (len(a), rank(-1), rank(3), s) == (19, 6, 6, 1)
        assert all({2*b*pow(x, -1, t) % t for x in a} != a for b in a)
    if p in (69001, 82009):
        assert (len(d), len(r), len(f)) == ((16, 7, 10) if p == 69001 else (16, 9, 8))
        assert len(d | {x*p % t for x in d}) <= phi//2
        assert (len(d)+len(f) > phi//2) == (p == 82009)
        assert len(r)+len(f) > len(d)
        for x in r & f:
            assert p*x % t in d and -p*p*x % t in d
    print(p, 'offset', t, 'R(-1), R(3), S', rank(-1), rank(3), s,
          'returns', len(r), len(f), 'on', len(d), 'residues')


def long_rows():
    for p, t, expected in [(1201, 63671, 5508), (2521, 205467, 3509),
                            (4561, 330203, 17), (8803369, 513240435551, 4510)]:
        k = (p+t)//4
        h = t - p*k % t
        assert t > p and t % 4 == 3 and 4*k == p+t and prime(p)
        assert h == expected and 3*h < t and k*k % h == 0
        j = (p*k+h)//t
        assert t*j == p*k+h and gcd(k, h) == gcd(k, j)
        m, rem = divmod(k+j, h)
        assert not rem and m % 4 == 3 and (t*m-1)*h == 4*k*k
        assert (4*j-p)*t == p*p+4*h and j*j % h == 0
        assert gcd(k, j)**2 % h == 0
        z = p*k*j//h
        assert 4*k*j*z == p*(k*j+k*z+j*z)
        if p == 1201:
            assert not negative(p, t)
        else:
            assert negative(p, t)
        print(p, 'long', t, 'H', h, 'triple', k, j, z)

    found = []
    p = 1201
    for s in range(3, p, 4):
        k = (p+s)//4
        for r in divisors_of_square(k):
            if (4*r+1) % s == 0:
                g = gcd(r, k)
                found.append((s, r, k//g, g//(r//g)))
    assert sorted(found) == [(23,17,18,17), (23,2754,1,34), (31,1232,1,77),
                             (39,1550,1,62), (71,53,6,53), (339,13475,1,11),
                             (1043,18513,1,17)]


def nested():
    for p, m in [(184087607761, 2), (184147954201, 1)]:
        assert prime(p) and p % 840 == 1 and p % 11 == 2
        r = 311 * 529**(m-1)
        assert (11*p+1) % r == 0 and 11*p+1 > 72*r*r
        k = 11*((11*p+1)//311)
        t = 4*k-p
        assert negative(p, t) and k+1 < t < p
        for i in range(m):
            y = (11*p+1)//(311*529**i)
            assert k == y*11*529**i and not negative(p, y)
            assert all((4*y*z+sign) % t for z in divisors(k) for sign in (1,-1))
    for t in range(3, 48, 4):
        ds = divisors((p+t)//4)
        a = {m*d % t for d in ds for m in (1, p)}
        assert bool(a.intersection(-x % t for x in a)) == (t == 47)


def descent():
    p = 39769
    ratios = set()
    ts = list(triples(p, 4))
    assert len(ts) == 61
    for tr in ts:
        for x, y, _ in permutations(tr):
            g = gcd(x, y)
            if y//g % p == 0:
                ratios.add((x//g, y//g//p))
    count = 0
    for a, b in ratios:
        f, mp = a+p*b, 4*a*b*p
        for t in divisors(f):
            count += 1
            qs = set(primes_of(a*b))
            if gcd(t, mp) == 1:
                qs.add(-pow(t, -1, mp) % mp)
            for q in qs:
                if not (q < p and prime(q)):
                    continue
                for i in range(3):
                    d = q**i*(f//t)
                    h, rem = divmod(q*f+d, mp)
                    assert rem or q*h*a*p*b % d
    assert (len(ratios), count) == (116, 2378)


if __name__ == '__main__':
    for pair in [(69001,87), (82009,47), (570649,119), (4201,39),
                 (26209,19), (42169,19), (179089,115), (198409,115)]:
        returns(*pair)
    long_rows()
    nested()
    descent()
