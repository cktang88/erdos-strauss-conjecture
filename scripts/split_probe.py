"""Scope of the structured pair test on the four-offset residual sample.

Run python3 scripts/split_probe.py [exclusive bound]. No external packages.
The complete Type II test succeeds throughout the default sample.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import count
from math import gcd

from probe import divisors_of_square, early, first_ii, primes_below
from rank_probe import divisors


def pairs(p):
    """All ShortPair hits satisfying a*(u+a) | M, with split factors."""
    M = p//4
    for a in divisors(M):
        if a*a >= M:
            continue
        for D in divisors(M//a):
            u = D-a
            if u <= 0 or gcd(u, a) != 1 or 22*u*a >= p or M % (u*a) == 0:
                continue
            k = M//(a*D)
            T = 1+4*a*a*k
            for y in divisors(T):
                if D+y < 4*u*a:
                    continue
                t = T//y
                for e in divisors(D):
                    s = e*t
                    if (e+y) % (4*u*a) == 0 and 19 <= s < p:
                        assert (a*p+u) % s == 0 and (p+s) % (4*u*a) == 0
                        yield u, a, s, e, t, y


def classify(p):
    """Nested levels of survival of the structural and exchange tests."""
    level = 0
    for u, a, s, e, t, y in pairs(p):
        level = max(level, 1)
        if min(e, t, y) <= 1:
            continue
        level = 2
        if any((z+1) % (4*u*a) == 0 for z in divisors(a*p+u)):
            continue
        return 3
    return level


def first_product(p):
    """Compare Reverse with direct tests when both Type II rows miss at j."""
    M = p//4
    q = next(i for i in count(1) if M % i)
    if q % 4 != 3:
        return None
    j = (q+1)//4
    assert M % j == 0
    if (any((M+j+r) % q == 0 for r in divisors_of_square(M+j)) or
            any((p+4*r) % q == 0 for r in divisors_of_square(j))):
        return "Type II at j"
    T = 1+q*(M//j)
    assert not any((s+p) % (4*q) == 0 for s in divisors(p+q))
    direct = {s for s in divisors(q*p+1) if (s+p) % (4*q) == 0}
    reduced = {e*t for e in divisors(j) for t in divisors(T)
               if 1 < t < T and t % q != 1 and (e*t+p) % (4*q) == 0}
    assert direct == reduced
    if reduced:
        return "hit"
    return "composite miss" if any(1 < t < T for t in divisors(T)) else "prime miss"


def sample(bound):
    outcomes = Counter()
    totals = [0]*4
    first = [None]*4
    for p in primes_below(bound):
        if early(p):
            continue
        x = p//4+4
        if any((x+r) % 15 == 0 or (4*r+1) % 15 == 0 for r in divisors_of_square(x)):
            continue
        if first_ii(p) is None:
            raise RuntimeError(f"Investigate full Type II failure at {p}")
        status = first_product(p)
        if status is not None:
            outcomes[status] += 1
        i = classify(p)
        totals[i] += 1
        if first[i] is None:
            first[i] = p
    for i, label in enumerate(("no hit", "only trivial splits", "all nontrivial splits pass same-pair Type II",
                               "nontrivial split missing same-pair Type II")):
        print(label, totals[i], "first", first[i])
    print("Least missing product 3 mod 4", dict(outcomes))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, nargs="?", default=10**7)
    sample(parser.parse_args().bound)
