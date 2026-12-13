"""Test the new prime cutoff on reciprocal progressions. No third-party packages."""
from collections import Counter
from math import isqrt
from argparse import ArgumentParser

from probe import primes_below, early, divisors_of_square, nonresidues


def factors(n, primes):
    f = Counter()
    for d in primes:
        if d*d > n:
            break
        while n % d == 0:
            f[d] += 1
            n //= d
    if n > 1:
        f[n] += 1
    return f


def square_divs(f):
    divs = [1]
    for d, k in f.items():
        divs = [x * d**i for i in range(2*k+1) for x in divs]
    return divs


def test(p, t, q, r, f):
    """Exact ESC.Encounter.Test with f the factorization of K_t."""
    if r*t*t >= p*p or (q == r and f[q] == 1):
        return False
    m = ((p*t+1)//4)//(q*r)
    for D in square_divs(f-Counter([q, r])):
        L = 4*r*D
        if D < 4 or not t*t < L < p*p or (L+1) % t:
            continue
        R = 4*r*q*q*(m*m//D)
        if t*t < R < p*p:
            return True
    return False


def count(bound):
    limit = isqrt(127*bound)
    small = [p for p in range(2, limit+1) if all(p % d for d in range(2, isqrt(p)+1))]
    rows, inputs = Counter(), Counter()
    for p in primes_below(bound):
        if early(p) or any((4*d+1) % 15 == 0 for d in divisors_of_square((p+15)//4)):
            continue
        q = next(nonresidues(p))
        t0 = pow(-p, -1, 4*q)
        marks = {'examined'}
        supplied = set()
        for j in range(127):
            t = t0 + 4*q*j
            K = (p*t+1)//4
            assert K % q == 0
            f0 = factors(K//q, small)
            neg = [r for r in f0 if pow(r, p//2, p) == p-1]
            big = [r for r in neg if r >= 127]
            assert neg and not supplied.intersection(big)
            supplied.update(big)
            if not (19 <= t and 11*t*t < p*p):
                continue
            rows['eligible'] += 1
            f = f0 + Counter([q])
            safe = 44*max(f)**2 < p*p
            rows['prime cutoff excludes'] += not safe
            rows['has large negative'] += bool(big)
            rows['large negative, cutoff excludes'] += bool(big) and not safe
            if not safe:
                continue
            if not any(t*t < 4*d and d < K and (4*d+1) % t == 0 for d in square_divs(f)):
                continue
            marks.add('short divisor')
            rows['short divisor'] += 1
            if any(test(p, t, q, r, f) for r in neg):
                marks.add('seed retained')
                rows['seed retained'] += 1
                if any(test(p, t, q, r, f) for r in big):
                    marks.add('seed plus large second')
                    rows['seed plus large second'] += 1
            else:
                choices = set(neg + [q])
                if not any(test(p, t, a, b, f) for a in choices for b in choices):
                    continue
            marks.add('any two occurrences')
            rows['any two occurrences'] += 1
        assert len(supplied) >= 27
        inputs.update(marks)
    print('Rows', sorted(rows.items()))
    print('Inputs', sorted(inputs.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=10**6)
    args = parser.parse_args()
    if args.bound < 3:
        parser.error("Use a bound of at least three")
    count(args.bound)
