"""Reproduce the signed rotation controls using integer arithmetic only."""

from math import gcd


def primes_of(n):
    assert n > 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def negative(p, n):
    return pow(n, (p - 1) // 2, p) == p - 1


def tags(p, e, u, signed):
    assert 0 < u < p and gcd(u, e) == 1 and (u * u + 5 * e * e) % p == 0
    labels = [e, 2 * e + u, 2 * e + 3 * u]
    if signed:
        labels += [abs(2 * e - u), abs(2 * e - 3 * u)]
    result = set()
    for n in labels:
        assert negative(p, n)
        factors = {q for q in primes_of(n) if negative(p, q)}
        assert factors and not (result & factors)
        result.update(factors)
    return result


def trial(p, q):
    """First short reflected one-copy hit, or None after both progressions."""
    a = 4 * q
    k = pow(-p, -1, a)
    for w in range(p // a + 1, (2 * p - 1) // a + 1):
        s = a * w - p
        assert 1 < s < p
        first = (s * k - 1) // a
        assert 0 < first < s and a * first + 1 == s * k
        for flip, start in [(False, first), (True, s - (p * w) % s)]:
            for d in range(start, w + 1, s):
                if w * w % d == 0:
                    r = w * w // d if flip else d
                    assert (a * r + 1) % s == 0 and w * w % r == 0
                    return w, s, r
    return None


def divisors_of_square(n):
    divs = [1]
    m = n
    for f in primes_of(n):
        power = 1
        previous = divs.copy()
        while m % f == 0:
            m //= f
            for _ in range(2):
                power *= f
                divs.extend(power * d for d in previous)
    assert m == 1
    return divs


def least_offset(p, q):
    a = 4 * q
    k = pow(-p, -1, a)
    c = (p * k + 1) // a
    return any(d <= c and (d + c) % k == 0 for d in divisors_of_square(c))


def direct_check(p, q):
    """Independent ordinary divisor enumeration of W squared."""
    for w in range(p // (4 * q) + 1, (2 * p - 1) // (4 * q) + 1):
        s = 4 * q * w - p
        divs = divisors_of_square(w)
        if any((4 * q * r + 1) % s == 0 for r in divs):
            return True
    return False


def check(p, e, root, expected_plus, expected_signed, expected_least):
    assert list(primes_of(p)) == [p] and p > 30
    assert e == next(i for i in range(2, p) if negative(p, i))
    roots = [u for u in (root, p - root) if u % e]
    assert roots
    candidates = [set.union(*(tags(p, e, u, sign) for u in roots))
                  for sign in [False, True]]
    found = {}
    for q in sorted(candidates[1]):
        row = trial(p, q)
        assert (row is not None) == direct_check(p, q)
        if row is not None:
            found[q] = row
    assert candidates[0] & found.keys() == expected_plus
    assert set(found) == expected_signed, found
    least = {q for q in candidates[1] if least_offset(p, q)}
    assert least == expected_least and least <= found.keys(), least
    print(p, 'least offsets', sorted(least), 'plus', sorted(candidates[0]), 'signed', sorted(candidates[1]), 'hits', found)


if __name__ == '__main__':
    check(120121, 19, 27424, {23, 37}, {23, 31, 37}, {23, 31, 37})
    check(3072001, 29, 1436678, set(), {109}, {109})
    check(21079081, 31, 9475737, set(), {73}, set())
