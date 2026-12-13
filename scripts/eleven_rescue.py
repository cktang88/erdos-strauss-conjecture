"""Exact norm misses and both Type II rows, using the filters of safe_prime.py."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import gcd, isqrt, prod

from sympy import divisors, factorint, isprime, primerange

from large_g import first_rescue
from probe import divisors_of_square, early

MORDELL = (1, 121, 169, 289, 361, 529)


def residual(p):
    return (p % 840 in MORDELL and -p % 44 in (27, 31) and isprime(p)
            and not early(p)
            and not any((4*d+1) % 15 == 0 for d in divisors_of_square((p+15)//4)))


def candidates(bound):
    # The exact filters are reapplied after this necessary-condition sieve.
    # At 11 the factors of (p+11)/12 are 1 mod 11 except one of class p.
    step = 9240
    primes = list(primerange(13, min(1000, isqrt(bound)+1)))
    for r in range(min(step, bound)):
        if r % 840 not in MORDELL or -r % 44 not in (27, 31):
            continue
        n = (bound-1-r)//step+1
        live = bytearray(b'\1')*n
        for l in primes:
            inv = pow(step, -1, l)
            for t, bad in [(0, True), (3, l % 3 == 2), (7, l % 7 not in (1, 2, 4)),
                           (11, l % 11 not in (1, r % 11)), (15, l % 15 not in (1, 2, 4, 8))]:
                if bad:
                    i = (-r-t)*inv % l
                    if t == 0 and step*i+r == l:
                        i += l
                    if i < n:
                        live[i::l] = bytes((n-1-i)//l+1)
        for i, flag in enumerate(live):
            if flag:
                p = step*i+r
                if p % 9 != 7 and residual(p):
                    yield p


def miss(p):
    assert p % 5 == 1 and pow(11, (p-1)//2, p) == p-1
    f = factorint((p*p+44)//15)
    assert 15*prod(l**e for l, e in f.items()) == p*p+44
    assert all(isprime(l) for l in f)
    labels = sorted(l % 44 for l, e in f.items() for _ in range(e))
    residues = {1, 3, 5, 15}
    for z in labels:
        residues |= {a*z % 44 for a in residues}
    if -p % 44 in residues:
        return None
    return tuple(z for z in labels if z != 1), labels.count(1), f


def rows(p, h):
    t = 4*h-1
    x = p//4+h
    return (any((p+4*d) % t == 0 for d in divisors_of_square(h)),
            any((x+d) % t == 0 for d in divisors_of_square(x)))


def label_hits(p, f):
    for l, eligible, h, rs in [
            (89, p % 11 == 6, 1224, (81, 93636)),
            (37, p % 7 == 2, 324, (486, 17496)),
            (683, p % 683 == 582, 854, (196,)),
            (47, p % 47 == 35, 12, (3,))]:
        if l in f and eligible:
            assert any(h*h % r == 0 and (p+4*r) % (4*h-1) == 0 for r in rs)
            yield l
    if 23 in f and p % 23 == 5 and p % 27 == 4:
        x = p//4+6
        assert x*x % 729 == 0 and (x+729) % 23 == 0
        yield 23


def lifted_roots():
    """Find same-modulus dual pairs for m | 165 and 11 < prime l < 5000."""
    for l in primerange(12, 5000):
        for m in divisors(165):
            t = l*m
            if t % 4 != 3:
                continue
            h = (t+1)//4
            for P in (2, 6):
                matches = {(-4*r % l, r) for r in divisors_of_square(h)
                           if (16*r*r+44) % l == (4*r+1) % gcd(m, 15) == 0
                           and (m % 11 or (4*r+P) % 11 == 0)}
                if len({root for root, _ in matches}) == 2:
                    print('Both roots (l, m, p%11, h, roots and divisors)', l, m, P, h, sorted(matches))


def controls():
    # Larger directed searches. Each example is checked here without a sieve.
    for p in (138571025401, 45354542521, 51781008241, 29132612401, 41349956881):
        assert residual(p)
        rs, ones, f = miss(p)
        print('Control', p, rs, ones, f, first_rescue(p), list(label_hits(p, f)))
    assert not residual(8803369) and first_rescue(8803369) == (27, 0, 121)


def survey(bound):
    counts, kinds, labels, first, masks = (Counter() for _ in range(5))
    data = defaultdict(list)
    for p in candidates(bound):
        counts['eligible'] += 1
        item = miss(p)
        if item is None:
            continue
        rs, ones, f = item
        counts['miss'] += 1
        counts['one or more neutral'] += ones > 0
        counts['two or more neutral'] += ones > 1
        counts['repeated neutral prime'] += any(l % 44 == 1 and f[l] > 1 for l in f)
        sig = (23,) if set(rs) == {23} else rs
        if sig == (23,):
            counts['pure length '+str(len(rs))] += 1
        tests = list(label_hits(p, f))
        labels.update(tests)
        counts['label hit'] += bool(tests)
        ans = first_rescue(p)
        if ans is None:
            raise ValueError(('No Type II rescue', p, rs))
        h, d, k = ans
        assert h >= 5 and 12*h*h <= p-1
        at5, at6 = rows(p, 5), rows(p, 6)
        assert (h == 5) == any(at5) and (h > 6) == (not any(at5+at6))
        masks[tuple(map(int, at5+at6))] += 1
        kinds['both' if d and k else 'dual' if d else 'fixed'] += 1
        first[h] += 1
        data[-p % 44, sig].append((p, h, d, k))
    for c in (counts, masks, kinds, first, labels):
        print(sorted(c.items()))
    print('target list count misses19 misses23 missesBoth example(p,h,d,k) latest')
    for s, v in sorted(data.items()):
        late = [w for w in v if w[1] > 6]
        print(*s, len(v), sum(h > 5 for _, h, _, _ in v),
              sum(not any(rows(p, 6)) for p, *_ in v), len(late), min(late, default=None),
              max(v, key=lambda w: (w[1], w[0])))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=10**9)
    args = parser.parse_args()
    if not 2 <= args.bound <= 10**9:
        parser.error('use 2 <= bound <= 10^9')
    lifted_roots()
    controls()
    survey(args.bound)
