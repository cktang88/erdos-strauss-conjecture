"""Carry divisors from p² + 44 to p² + 4du². Run with Python and SymPy."""
from collections import Counter

from sympy import isprime

from large_g import first_rescue
from probe import divisors_of_square, early, primes_below


def eligible(p):
    return (44 < p and pow(11, (p-1)//2, p) == p-1 and not early(p)
            and all((4*d+1) % 15 for d in divisors_of_square((p+15)//4)))


def targets(p, d, u):
    """NormSwitch.short permits looking only at s < p. Here p is prime."""
    m = 4*d*u
    n = p*p + m*u
    assert m % p
    for s in range(-p % m, p, m):
        if n % s == 0:
            w = n//s
            assert (w+p) % m == 0
            yield s, w


def split(p, d, u, pair):
    """Check both possible allocations of 15 via the translated cofactor."""
    s, w = pair
    j, rem = divmod(d*u*u-11, 15)
    assert rem == 0
    c = (p*p+44)//15 + 4*j
    assert 15*c == s*w
    result = set()
    for a in (1, 3):
        for t in pair:
            if t % a == 0 and c % (t//a) == 0:
                assert (a*(t//a)+p) % (4*d*u) == 0
                result.add(a)
    assert result
    return result


def vary_u(p):
    kept = set()
    allocations = set()
    for u in range(2, (p-1)//44+1):
        for pair in targets(p, 11, u):
            for r in (1, 3, 5, 15):
                if (u*u-1) % r == 0:
                    kept.add(r)
            if (u*u-1) % 15 == 0:
                allocations.update(split(p, 11, u, pair))
    return kept, tuple(sorted(allocations))


def vary_d(p):
    for d in range(26, (p-1)//4+1, 15):
        if pow(d, (p-1)//2, p) != p-1:
            continue
        for pair in targets(p, d, 1):
            split(p, d, 1, pair)
            return d, pair[0]
    return None


def survey():
    misses = [p for p in primes_below(10**7) if eligible(p)
              and not any(targets(p, 11, 1))]
    assert len(misses) == 68
    counts = Counter()
    branches = Counter()
    alternatives = []
    for p in misses:
        kept, allocations = vary_u(p)
        counts.update(kept)
        branches[allocations] += 1
        if 15 not in kept:
            alternatives.append((p, vary_d(p)))
    print('Fixed d=11, number retaining each common divisor', sorted(counts.items()))
    print('Retaining 15, usable multipliers', sorted(branches.items()))
    print('Change d keeping 15, (p, (d, s))', alternatives)
    p = 38523601
    assert isprime(p) and p % 840 == 361 and eligible(p)
    # Include m >= p. By short, m >= 2p is impossible, leaving u < p/22.
    assert not any(any(targets(p, 11, u)) for u in range(1, (p-1)//22+1))
    print(p, 'all u fail through', (p-1)//22, 'Type II', first_rescue(p),
          'vary d', vary_d(p))


if __name__ == '__main__':
    survey()
