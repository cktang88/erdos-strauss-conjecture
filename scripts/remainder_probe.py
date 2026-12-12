"""Apply two division rules on misses of the complementary divisor search."""
from argparse import ArgumentParser
from collections import Counter
from math import gcd, isqrt

from factor_pairs import joined, offset
from probe import early, primes_below
from rank_probe import divisors


def division_hit(p, upper):
    """Use each 1 <= j <= sqrt(M) with j not dividing M, once per sign."""
    M = p//4
    for j in range(1, isqrt(M)+1):
        k, r = divmod(M, j)
        if not r:
            continue
        if upper:
            k, r = k+1, j-r
            U, A = 4*r-1, 4*j+1
        else:
            U, A = 4*r+1, 4*j-1
        g = gcd(U, A)
        u, a = U//g, A//g
        b = a*k-u if upper else a*k+u
        assert a*p+u == 4*j*b and 0 < u < a and (u+a) % 4 == 0
        # The two congruences require s odd.
        ds = tuple(t for t in divisors(b) if t % 2)
        m = 4*u*a
        for e in divisors(j):
            if e % 2 == 0:
                continue
            for t in ds:
                s = e*t
                if (s+p) % m == 0 or (s+1) % m == 0:
                    assert (a*p+u) % s == 0
                    return j, k, r, g, u, a, s
    return None


def sample(bound):
    counts = Counter()
    for p in primes_below(bound):
        if early(p) or offset(p, 4):
            continue
        if any(joined(p, j) for j in sorted(divisors(p//4))):
            counts['complementary'] += 1
            continue
        for upper in (False, True):
            hit = division_hit(p, upper)
            if hit:
                side = 'upper' if upper else 'lower'
                counts[side] += 1
                print(p, side, hit)
                break
        else:
            counts['miss'] += 1
            print(p, 'miss')
    print(dict(counts))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, nargs="?", default=10**7)
    sample(parser.parse_args().bound)
