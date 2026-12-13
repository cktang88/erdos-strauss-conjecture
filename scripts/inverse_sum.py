"""Exact additive-character sum after retaining the same quotient u and norm pair."""
from fractions import Fraction
from math import gcd

from sympy import divisors, isprime, mobius, primerange


def terms(p, q, u):
    """One candidate per divisor in the v-window. Collapse each additive sum exactly."""
    m = 4*q*u
    assert gcd(p, m) == 1
    norm = p*p + m*u
    for s in divisors(norm):
        w = norm//s
        if s >= w or not 16*q*(w+p)**2 <= (p*m)**2 <= 25*q*(w+p)**2:
            continue
        zero = Fraction()
        total = 0
        for e in divisors(u):
            mu = int(mobius(e))
            zero += Fraction(mu, m*e)
            total += mu * int((s+p) % (m*e) == 0)
            assert ((s+p) % (m*e) == 0) == ((w+p) % (m*e) == 0)
        a, v = (s+p)//m, (w+p)//m
        assert total == int((s+p) % m == 0 and gcd(a, v) == 1)
        if total:
            t, rem = divmod(a+v, u)
            assert rem == 0 and p*t+1 == 4*q*a*v and t % 4 == 3
            assert 0 < s < p < w and s*w == p*p + 4*q*u*u
        yield s+p, zero, total, (q, u, a, v, (a+v)//u)


def scan(p, bands=4, limit=127):
    assert isprime(p) and p % 4 == 1
    qs = [q for q in primerange(11, limit+1) if pow(q, p//2, p) == p-1]
    print('p', p, 'seeds', qs)
    for i in range(bands):
        count, main, hits = 0, Fraction(), []
        for q in qs:
            N = p//(20*q*2**i)
            assert N >= 4
            for u in range(1, p//(q*N)+1):
                m = 4*q*u
                for num, zero, total, hit in terms(p, q, u):
                    if m*N <= num <= 2*m*N:
                        count += 1
                        main += zero
                        if total:
                            hits.append(hit)
        print(i, count, f'{float(main):.9f}', f'{float(len(hits)-main):.9f}', hits)


if __name__ == '__main__':
    for p in (534601, 729242089):
        scan(p)
