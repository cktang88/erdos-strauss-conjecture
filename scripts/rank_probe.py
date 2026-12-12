"""Check rank and Type II depth at selected residual primes, with integer arithmetic.

Run python3 scripts/rank_probe.py [PRIME ...]. No third-party packages needed.
For the fixed-d localization see ESC/Rank.lean and research/Rank.md.
"""
from argparse import ArgumentParser
from math import isqrt


def divisors(n):
    """All positive divisors of a positive integer, in complementary pairs."""
    for a in range(1, isqrt(n) + 1):
        if n % a == 0:
            yield a
            if a*a != n:
                yield n//a


def square_divisors(n):
    # Every prime exponent up to twice its exponent in n splits into two.
    ds = list(divisors(n))
    return sorted({a*b for a in ds for b in ds})


def first_ii(p):
    for i in range(1, isqrt((p-1)//12) + 1):
        t, x = 4*i-1, p//4+i
        for r in square_divisors(i):
            if (p + 4*r) % t == 0:
                return i, 1, r
        for r in square_divisors(x):
            if (x + r) % t == 0:
                return i, 2, r
    return None


def residual_prime(p):
    if p < 5 or p % 4 != 1 or any(p % q == 0 for q in range(2, isqrt(p)+1)):
        return False
    for t in (3, 7, 11):
        x = (p+t)//4
        if any((x+r) % t == 0 or (4*r+1) % t == 0 for r in square_divisors(x)):
            return False
    return True


def squarefree_nonresidues(p):
    for d in range(2, (p+1)//2):
        if pow(d, p//2, p) == p-1 and all(d % (q*q) for q in range(2, isqrt(d)+1)):
            yield d


def localized_hit(p, d):
    """Return (limit, witness). The three exclusive cutoffs are 4dL, 4dL, L."""
    k = 4*d
    # Least positive L with 64 d^4 L^4 >= (4d+1) p^2.
    limit = 1 + isqrt(isqrt(((k+1)*p*p-1)//(64*d**4)))

    def valid(a, s):
        return (a > 0 and 2*a*d < p and 15 <= s < p and
                (k*a*a+1) % s == 0 and (p+s) % (k*a) == 0)

    for s in range(-p % k, min(p, k*limit), k):
        if s >= 15:
            for a in divisors((p+s)//k):
                if valid(a, s):
                    return limit, (a, s)
    for e in range(-pow(p, -1, k) % k, k*limit, k):
        for a in divisors((p*e+1)//k):
            s, rem = divmod(k*a*a+1, e)
            if rem == 0 and valid(a, s):
                return limit, (a, s)
    for u in range(1, limit):
        step = k*u
        n = p*p + k*u*u
        # Trial-divide only by s in the required progression.
        for s in range(15 + (-p-15) % step, p, step):
            if n % s == 0:
                a = (p+s)//step
                if valid(a, s):
                    return limit, (a, s)
    return limit, None


def report(p):
    if not residual_prime(p):
        raise ValueError(f"{p} is not a residual prime")
    print(f"p={p} first Type II (i, row, r)={first_ii(p)}")
    for rank, d in enumerate(squarefree_nonresidues(p), 1):
        limit, witness = localized_hit(p, d)
        print(f"  rank={rank} d={d} L={limit} (a, s)={witness}")
        if witness:
            return
    print("  No squarefree hit")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*", default=[166184929])
    for prime in parser.parse_args().primes:
        report(prime)
