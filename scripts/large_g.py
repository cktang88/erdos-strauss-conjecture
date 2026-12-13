"""Measure the five nonunit large-prime tests on fiber.py's retained rows."""
from argparse import ArgumentParser
from collections import Counter
from math import isqrt

from encounter import factors
from fiber import divisors
from probe import divisors_of_square, early, nonresidues, primes_below


PAIRS = ((2, 2), (3, 3), (6, 2), (6, 3), (6, 6))


def retained(p, top, primes):
    for t in range(19, top+1, 4):
        if 11*t*t >= p*p:
            continue
        K = (p*t+1)//4
        f = factors(K, primes)
        if 44*max(f)**2 >= p*p:
            continue
        S = {d % t for d in divisors(f)}
        if t-1 not in S:
            yield t, K, f, any(t-x in S for x in S)


def first_rescue(p):
    """Return the first index, least dual witness and least fixed witness."""
    for h in range(1, isqrt((p//4)//3)+1):
        x = p//4+h
        dual = min((r for r in divisors_of_square(h) if (p+4*r) % (4*h-1) == 0), default=0)
        fixed = min((r for r in divisors_of_square(x) if (x+r) % (4*h-1) == 0), default=0)
        if dual or fixed:
            return h, dual, fixed
    return None


def own_dual(p, t, q):
    if q % 4 != 3 or 12*q > (t-1)*(t-9):
        return False
    return any((p+4*r) % q == 0 for r in divisors_of_square((q+1)//4))


def survey(bound, top):
    limit = isqrt((bound*top+1)//4)
    primes = [p for p in range(2, limit+1) if all(p % d for d in range(2, isqrt(p)+1))]
    rows, inputs, occurrences = Counter(), Counter(), Counter()
    pairs, types, first, rescue = Counter(), Counter(), Counter(), Counter()
    failures = []
    latest = (0, 0, 0, 0)
    for p in primes_below(bound):
        if early(p) or any((4*d+1) % 15 == 0 for d in divisors_of_square((p+15)//4)):
            continue
        seed = next(nonresidues(p))
        marks = {'examined'}
        for t, K, f, hit in retained(p, top, primes):
            flags = {'retained'}
            if hit:
                flags.add('opposite')
            matched = 0
            for q in f:
                if q <= 6*t:
                    continue
                tags = {'large'}
                neg = pow(q, (p-1)//2, p) == p-1
                if neg:
                    tags.add('negative')
                if own_dual(p, t, q):
                    tags.add('own dual')
                    print('Own dual (p, t, q)', (p, t, q))
                allowed = [(k, a) for k, a in PAIRS if (t+1) % (4*k) == 0]
                marked = K % (seed*q) == 0
                if marked and neg:
                    tags.add('marked negative')
                if neg and allowed:
                    tags.add('eligible negative')
                matches = [(k, a) for k, a in allowed if (a+(k//a)*q) % t == 0]
                assert len(matches) <= 1
                if matches:
                    k, a = matches[0]
                    d, rem = divmod(K, k*q)
                    assert rem == 0 and hit and neg and (4*d*a*a+1) % t == 0
                    s = (4*d*a*a+1)//t
                    assert s >= 19 and (s+p) % (4*d*a) == 0
                    pairs[k, a] += 1
                    tags.add('G')
                    matched += 1
                    if t < s:
                        tags.add('G short reciprocal')
                    if marked:
                        t0 = pow(-p, -1, 4*seed)
                        j = t//(4*seed)
                        x0 = -p % (4*seed)
                        c = (x0*t0-1)//(4*seed)
                        i = s//(4*seed)
                        h = K//(seed*q)
                        assert K == seed*q*h
                        assert s == x0+4*seed*i and t == t0+4*seed*j
                        assert a*a*h == k*(c+x0*j+t*i)
                        tags.add('G marked')
                        if t < s:
                            assert i >= j
                            tags.add('G marked short')
                        if not i:
                            tags.add('G marked i=0')
                            if t < s:
                                tags.add('G marked i=0 short')
                                if seed <= 19:
                                    assert (seed, t, s, k, a, d) == (13, 31, 47, 2, 2, 91)
                                    assert (p+8) % 39 == 0
                occurrences.update(tags)
                flags.update(tags)
            if matched > 1:
                flags.add('multiple G')
            if hit and 'eligible negative' in flags:
                flags.add('opposite and eligible negative')
            if hit and 'negative' in flags:
                flags.add('opposite and negative')
            rows.update(flags)
            marks.update(flags)
        inputs.update(marks)
        if 'G' in marks:
            continue
        failures.append(p)
        ans = first_rescue(p)
        if ans is None:
            types['unresolved'] += 1
            continue
        h, dual, fixed = ans
        first[h] += 1
        latest = max(latest, (h, p, dual, fixed))
        types['both' if dual and fixed else 'dual' if dual else 'fixed'] += 1
        rescue[h, dual, fixed] += 1
    for name, c in [('Occurrences', occurrences), ('Rows', rows), ('Inputs', inputs),
                    ('Pairs', pairs), ('Miss first rescue', types), ('Miss first index', first)]:
        print(name, sorted(c.items()))
    print('Miss count', len(failures), 'first five', failures[:5])
    print('Latest first rescue (h, p, dual, fixed)', latest)
    print('Most frequent first witnesses (h, dual, fixed)', rescue.most_common(5))


def small_seeds():
    # Necessary conditions for a marked hit with i=0 and t<s.
    candidates = [(ell, t, s, a) for ell in (11, 13, 17, 19)
                  for t in range(19, 4*ell, 4) for s in range(t+4, 4*ell, 4)
                  for a in (2, 3, 6)
                  if (s*t-1) % (4*ell*a*a) == 0 and pow(-s, ell//2, ell) == ell-1]
    assert candidates == [(13, 31, 47, 2)]
    print('Small seed candidates (ell, t, s, a)', candidates)
    # The next seed admits a local hit. This is a separate control above 10^7.
    p, q, t, s, d, k, a = 21917809, 503963, 55, 87, 299, 2, 2
    assert all(n % r for n in (p, q) for r in range(2, isqrt(n)+1))
    assert p % 840 == 529 and next(nonresidues(p)) == 23
    assert not early(p) and all((4*r+1) % 15 for r in divisors_of_square((p+15)//4))
    assert p*t+1 == 4*k*q*d and d % 23 == 0 and s*t == 4*d*a*a+1
    assert q > 6*t and (t+1) % (4*k) == (a+q) % t == 0 and t < s < 4*23
    assert 11*t*t < p*p and 44*q*q < p*p
    assert all((v+1) % t for v in divisors({2: 1, 13: 1, 23: 1, q: 1}))
    assert first_rescue(p) == (6, 0, 68924)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=10**7, help='exclusive upper bound for p')
    parser.add_argument('--top', type=int, default=199, help='inclusive upper bound for t')
    args = parser.parse_args()
    if args.bound < 3 or args.top < 19:
        parser.error('use --bound >= 3 and --top >= 19')
    small_seeds()
    survey(args.bound, args.top)
