"""Check every nontrivial coset capacity on the restricted reciprocal rows."""
from math import isqrt, prod

from encounter import factors, square_divs
from fiber import divisors
from probe import divisors_of_square, early, first_ii


def prime_factors(n):
    return factors(n, range(2, isqrt(n)+1))


def certificate(S, t, odd_only=False):
    """Search cosets of prime order excluding {1,-1}. See research/Cosets.md."""
    phi = prod((r-1)*r**(e-1) for r, e in prime_factors(t).items())
    primes = [r for r in prime_factors(phi) if r < len(S) and (not odd_only or r > 2)]
    neg = {t-u for u in S}
    for x in S & neg:
        inv = pow(x, -1, t)
        for y in (S | neg) - {x, t-x}:
            g = y*inv % t
            for r in primes:
                if pow(g, r, t) != 1:
                    continue
                C = {x*pow(g, i, t) % t for i in range(r)}
                assert len(C) == r
                if len(S & C) + len(neg & C) > r:
                    return r, x, g
    return None


def rows(p):
    """Sieve K = K_19 + pj over the full range 19 <= t and 11t² < p²."""
    top = (isqrt((p*p-1)//11)-19)//4+1
    a = (19*p+1)//4
    values = [p*j+a for j in range(top)]
    fs = [{} for _ in values]
    limit = isqrt(values[-1])+1
    assert limit < p
    sieve = bytearray([1])*limit
    for r in range(2, limit):
        if not sieve[r]:
            continue
        if r*r < limit:
            sieve[r*r:limit:r] = bytes(1+(limit-1-r*r)//r)
        for j in range(-a*pow(p, -1, r) % r, top, r):
            e = 0
            while values[j] % r == 0:
                values[j] //= r
                e += 1
            assert e > 0
            fs[j][r] = e
    for j, rem in enumerate(values):
        f = fs[j]
        if rem > 1:
            f[rem] = 1
        assert prod(r**e for r, e in f.items()) == a+p*j
        if 44*max(f)**2 >= p*p:
            continue
        t = 4*j+19
        S = {d % t for d in divisors(f)}
        if t-1 not in S and any(t-x in S for x in S):
            yield t, S, f


def test(p):
    assert prime_factors(p) == {p: 1} and p % 840 in {1, 121, 169, 289, 361, 529}
    assert not early(p) and not any((4*d+1) % 15 == 0 for d in divisors_of_square((p+15)//4))
    assert first_ii(p) == 5
    hits, short, odd, any_order = [], [], [], []
    for t, S, f in rows(p):
        hits.append(t)
        K = (p*t+1)//4
        if any(t*t < 4*d and d < K and (4*d+1) % t == 0 for d in square_divs(f)):
            short.append(t)
        if certificate(S, t, odd_only=True):
            odd.append(t)
        if certificate(S, t):
            any_order.append(t)
    print(p, "hits", len(hits), "short", len(short), "odd", odd, "all", any_order)
    print("short offsets", short)
    return len(hits), len(short), odd, any_order


if __name__ == "__main__":
    test(134401)
    test(2636929)
