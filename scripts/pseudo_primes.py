"""Program B, milestone B2: do composite inputs behave like primes?

Runs the residual pipeline of probe.py (Mordell classes, early offsets 3, 7, 11,
then the complete QuickII range 3i^2 <= M) on composite n in place of p. Every
test used is an algebraic identity valid for any n = 4M+1, and each reported hit
is turned into an explicit triple and checked exactly.

Two criteria are reported. A hit is any triple the pipeline finds. A coprime
hit is a Type I or Type II triple in the sense of Elsholtz and Tao: one
denominator divisible by n and the other two coprime to n, or two divisible by n
and the third coprime. By their Prop. 1.6 odd squares have no coprime hits; some
have hits sharing a factor with n, inherited from a divisor.

Finite computation only. Requires SymPy.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from sympy import factorint, isprime

from hard_primes import CLASSES, divisors_of_square


def hits(n):
    """Successful tests in pipeline order as (label, s, x, N, d).

    A hit means 4/n - 1/x = s/N, d | N^2 and d = -N mod s, so s/N = 1/y + 1/z.
    """
    for s in (3, 7, 11):
        x = (n+s)//4
        for r in divisors_of_square(x):
            if (x+r) % s == 0:
                yield ('early', s, x, n*x, n*r)
            if (4*r+1) % s == 0:
                yield ('early', s, x, n*x, x*x//r)
    for i in range(1, isqrt((n-1)//12)+1):
        t = 4*i-1
        for r in divisors_of_square(i):
            if (n+4*r) % t == 0:
                yield (i, t, n*i, n*i, r)
        x = n//4+i
        for r in divisors_of_square(x):
            if (x+r) % t == 0:
                yield (i, t, x, n*x, n*r)


def coprime(n, xyz):
    """Type I or Type II: n divides one or two denominators, the rest are coprime to n."""
    full = sum(v % n == 0 for v in xyz)
    return full in (1, 2) and all(v % n == 0 or gcd(v, n) == 1 for v in xyz)


def first(n, need_coprime):
    for h in hits(n):
        xyz = triple(n, *h[1:])
        if not need_coprime or coprime(n, xyz):
            return h
    return None


def triple(n, s, x, N, d):
    assert Fraction(4, n)-Fraction(1, x) == Fraction(s, N) and N*N % d == 0
    y, z = (N+d)//s, (N+N*N//d)//s
    assert (N+d) % s == 0 and (N+N*N//d) % s == 0
    assert Fraction(4, n) == Fraction(1, x)+Fraction(1, y)+Fraction(1, z)
    return x, y, z


def tally(st, h):
    st['miss' if h is None else 'early' if h[0] == 'early' else 'quick'] += 1
    if h is not None and h[0] != 'early':
        st[('index', h[0])] += 1


def line(label, st):
    idx = sorted(((k[1], v) for k, v in st.items() if isinstance(k, tuple)), reverse=True)
    return (f"{label:22s} early {st['early']:6d}  QuickII {st['quick']:5d}  miss {st['miss']:4d}"
            f"  latest first indices {idx[:4]}")


def main():
    ap = ArgumentParser()
    ap.add_argument('--bound', type=int, default=10**6)
    ap.add_argument('--show', type=int, default=5)
    ap.add_argument('--near', type=int, nargs='*',
                    help='instead, test n = m k^2 for each m given, k up to --kmax')
    ap.add_argument('--kmax', type=int, default=2000)
    a = ap.parse_args()
    if a.near:
        for m in a.near:
            assert m % 840 in CLASSES and all(e == 1 for e in factorint(m).values())
            st = {c: Counter() for c in (False, True)}
            for k in range(11, a.kmax+1):
                if k % 2 and k % 3 and k % 5 and k % 7:
                    for c in (False, True):
                        tally(st[c], first(m*k*k, c))
            print(f'm={m}')
            for c in (False, True):
                print('  '+line('coprime hit' if c else 'any hit', st[c]))
        return
    st = {(kind, c): Counter() for kind in ('prime', 'square', 'other') for c in (False, True)}
    hard = []
    for base in range(0, a.bound, 840):
        for cls in CLASSES:
            n = base+cls
            if n < 25 or n >= a.bound:
                continue
            kind = 'prime' if isprime(n) else 'square' if isqrt(n)**2 == n else 'other'
            for c in (False, True):
                h = first(n, c)
                tally(st[kind, c], h)
                if c and kind == 'other' and h is not None and h[0] != 'early':
                    hard.append((h[0], n))
    for (kind, c), counter in st.items():
        print(line(f"{kind} ({'coprime hit' if c else 'any hit'})", counter))
    for i, n in sorted(hard, reverse=True)[:a.show]:
        print(f'composite {n} = {dict(factorint(n))}: first coprime hit at index {i}')


if __name__ == '__main__':
    main()
