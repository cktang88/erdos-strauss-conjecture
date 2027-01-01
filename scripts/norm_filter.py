"""Exact integer verification of the ternary test. Run with Python and SymPy."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from sympy import factorint, isprime, jacobi_symbol, primerange

HARD = (8803369, 1001547692209, 100001296903369)
OTHERS = [(u, 1) for u in (1044241, 6207601, 2521**2)]
CONTROLS = [(241, 2), (1129, 3), (2521, 3), (12241, 3), (83449, 4), (2763601, 5)]


def solve(p, t, x, c, target, control):
    e, remainder = divmod(x*x, c)
    assert remainder == 0
    if target == -1:
        y, z = p*(x+c), p*(x+e)
    else:
        y, z = p*(x+p*c), p*x+e
    assert y % t == z % t == 0
    y, z = y//t, z//t
    assert y % p == 0 and (z % p == 0) == (target == -1)
    assert p*(x*y+y*z+x*z) == 4*x*y*z
    assert control == 1 or gcd(x, y, z) % control
    return tuple(sorted((x, y, z)))


def check(p, t, control=1):
    """Tests every nonempty choice of reserves from the distinct factors.
    Remaining factors form the core. Return the first certificate, when found.
    """
    assert p % 4 == 1 and t % 4 == 3 and gcd(p, t) == 1 and 0 < t < p
    x = (p+t)//4
    primes = sorted(map(int, factorint(x)))
    units = [a for a in range(t) if gcd(a, t) == 1]
    N = len(units)
    if not primes or 3**(len(primes)-1) < N:
        # J translates can cover at most J * 3**(len(primes)-J) classes.
        return
    for J in range(1, len(primes)+1):
        M = 3**(len(primes)-J)
        if J*M < N:
            break
        for reserves in combinations(primes, J):
            core = [r for r in primes if r not in reserves]
            counts = Counter({1: 1})
            for r in core:
                old, counts = counts, Counter()
                for u, multiplicity in old.items():
                    for exponent in (-1, 0, 1):
                        counts[u*pow(r, exponent, t) % t] += multiplicity
            assert sum(counts.values()) == M
            inv = [pow(b, -1, t) for b in reserves]
            if any(all(counts[u*v % t] == 0 for v in inv) for u in units):
                continue
            W = sum(prod((N*counts[u*v % t]-M)**2 for v in inv) for u in units)
            if W*4**J >= M**(2*J):
                continue
            # Independent rational enumeration. Each used ratio selects one c.
            classes = Counter()
            triples = {-1: set(), -p: set()}
            for exponents in product((-1, 0, 1), repeat=len(core)):
                num = prod(r for r, e in zip(core, exponents) if e == 1)
                den = prod(r for r, e in zip(core, exponents) if e == -1)
                for b in reserves:
                    c, rem = divmod(x*den, b*num)
                    assert rem == 0
                    u = x*pow(c, -1, t) % t
                    classes[u] += 1
                    for target in triples:
                        if u == target % t:
                            triples[target].add(solve(p, t, x, c, target, control))
            assert all(2*N*classes[u] > M for u in units)
            assert all(4*N*len(solutions) > M for solutions in triples.values())
            return core, reserves, Fraction(W, M**(2*J)), [len(s) for s in triples.values()]


def main():
    # The all-positive sign condition blocks dual hits, not direct ones.
    for p in primerange(841, 250000):
        if p % 840 != 1:
            continue
        for t in range(3, 60, 4):
            if all(pow(int(r), (p-1)//2, p) == 1 for r in factorint(t)):
                i = (t+1)//4
                assert jacobi_symbol(-p, t) == -1
                assert all(jacobi_symbol(r, t) == 1 for r in factorint(i))
    for p, control in [(u, 1) for u in HARD]+OTHERS+CONTROLS:
        hits = {}
        for t in range(3, min(1000, p), 4):
            if gcd(p, t) == 1:
                result = check(p, t, control)
                if result is not None:
                    hits[t] = result
        print(p, 'prime' if isprime(p) else 'composite', 'j', control,
              'certificates', len(hits), 'first', next(iter(hits.items()), None))
    example = next((p, t, result) for p in primerange(841, 1000000) if p % 840 == 1
                   for t in range(7, 60, 4)
                   if all(pow(int(r), (p-1)//2, p) == 1 for r in factorint(t))
                   if (result := check(p, t)) is not None)
    print('Positive signs at every prime dividing t, yet direct hits', example)


if __name__ == '__main__':
    main()
