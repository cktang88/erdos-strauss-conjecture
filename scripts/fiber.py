"""Test CRT fiber bounds on reciprocal rows, using q=1 to keep all divisors."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt

from encounter import factors
from probe import divisors_of_square, early, primes_below


@lru_cache(None)
def phi(n):
    return sum(gcd(i, n) == 1 for i in range(n))


@lru_cache(None)
def splits(t):
    return [(t//b, b) for b in range(2, t) if t % b == 0 and gcd(t//b, b) == 1]


def divisors(f):
    ds = [1]
    for r, k in f.items():
        ds = [d*r**e for d in ds for e in range(k+1)]
    return ds


def fiber(S, a, b):
    # Reduction from S mod ab to (mod a, mod b) is injective.
    counts = Counter(x % a for x in S)
    return any(counts[c] + counts[-c % a] > phi(b) for c in counts)


def compare(bound=10**7, top=199):
    limit = isqrt((bound*top+1)//4)
    primes = [p for p in range(2, limit+1) if all(p % i for i in range(2, isqrt(p)+1))]
    rows, inputs = Counter(), Counter()
    for p in primes_below(bound):
        if early(p) or any((4*d+1) % 15 == 0 for d in divisors_of_square((p+15)//4)):
            continue
        marks = {'examined'}
        for t in range(19, top+1, 4):
            if 11*t*t >= p*p:
                continue
            K = (p*t+1)//4
            f = factors(K, primes)
            if 44*max(f)**2 >= p*p:
                continue
            S = {d % t for d in divisors(f)}
            if t-1 in S:
                continue
            hit = any(-x % t in S for x in S)
            dense = 2*len(S) > phi(t)
            local = any(fiber(S, a, b) for a, b in splits(t))
            assert hit or not (dense or local)
            assert hit == any((4*d+1) % t == 0 for d in divisors_of_square(K))
            flags = {'retained': True, 'hit': hit, 'dense': dense,
                     'proper CRT split': local, 'either': dense or local,
                     'hit with split available': hit and bool(splits(t)),
                     'hit with split, both bounds miss': hit and bool(splits(t)) and not (dense or local)}
            for label, flag in flags.items():
                if flag:
                    rows[label] += 1
                    marks.add(label)
        inputs.update(marks)
    print("Rows", sorted(rows.items()))
    print("Inputs", sorted(inputs.items()))


if __name__ == "__main__":
    compare()
