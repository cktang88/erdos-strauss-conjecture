"""Reproduce the early filters and probe the least-nonresidue shortcut.

The input bound is exclusive. Python integer tests only, no external packages.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import isqrt


def primes_below(bound):
    sieve = bytearray(b'\x01') * bound
    sieve[:2] = b'\x00\x00'
    for q in range(2, isqrt(bound - 1) + 1):
        if sieve[q]:
            sieve[q*q::q] = bytes((bound - 1 - q*q)//q + 1)
    for base in range(0, bound, 840):
        for r in (1, 121, 169, 289, 361, 529):
            if base + r < bound and sieve[base + r]:
                yield base + r


@lru_cache(maxsize=4096)
def divisors_of_square(x):
    """Build divisors of x² from the factorization of x."""
    divs = [1]
    q = 2
    while q*q <= x:
        if x % q == 0:
            power = 0
            while x % q == 0:
                x //= q
                power += 2
            divs = [d*q**k for k in range(power+1) for d in divs]
        q = 3 if q == 2 else q+2
    if x > 1:
        divs = divs + [d*x for d in divs] + [d*x*x for d in divs]
    return divs


def early(p):
    for s in (3, 7, 11):
        x = (p+s)//4
        if any((x+r) % s == 0 or (4*r+1) % s == 0 for r in divisors_of_square(x)):
            return True
    return False


def first_ii(p):
    for i in range(1, isqrt((p-1)//12)+1):
        t = 4*i-1
        if any((p+4*r) % t == 0 for r in divisors_of_square(i)):
            return i
        x = p//4+i
        if any((x+r) % t == 0 for r in divisors_of_square(x)):
            return i
    return None


def hit_at_d(p, d):
    """Check every admissible (a,u) for this d until a hit, using s=4adu-p."""
    for a in range(1, (p-1)//(2*d)+1):
        k = 4*a*d
        for s in range(k*((p+14)//k + 1) - p, p, k):
            if (k*a+1) % s == 0:
                return (d, a, s)
    return None


def nonresidues(p):
    for d in range(2, p//2+1):
        if pow(d, (p-1)//2, p) == p-1 and all(d % (k*k) for k in range(2, isqrt(d)+1)):
            yield d


def main(bound, after):
    histogram = Counter()
    late = []
    for p in primes_below(bound):
        if early(p):
            continue
        index = first_ii(p)
        if index is None:
            print("No Type II hit. Check Type I independently for", p)
            continue
        histogram[index] += 1
        if index > after:
            late.append((index, p))
    print("First Type II index and count", sorted(histogram.items()))
    print("Type II hits", sum(histogram.values()), "with first index above", after, len(late), flush=True)
    ranks = Counter()
    for index, p in sorted(late, reverse=True):
        for rank, d in enumerate(nonresidues(p), 1):
            witness = hit_at_d(p, d)
            if witness:
                ranks[rank] += 1
                print(f"p={p} i={index} rank={rank} (d,a,s)={witness}", flush=True)
                break
        else:
            print("No Type I hit for", p)
    print("First successful squarefree nonresidue rank and count", sorted(ranks.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=10**7)
    parser.add_argument('--after', type=int, default=12)
    args = parser.parse_args()
    if args.bound < 2 or args.after < 0:
        parser.error("Use a bound of at least two and a nonnegative cutoff")
    main(args.bound, args.after)
