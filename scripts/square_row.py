"""Exhaust both square-row prime choices at 2521, including long reflections."""
from math import gcd, isqrt


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if n != d*d:
                yield n//d


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def negative(q, p):
    return is_prime(q) and pow(q, p//2, p) == p-1


def choices(p):
    assert is_prime(p) and p % 840 == 1
    fixed, reflected = set(), set()
    m = p//4
    for j in range(1, m+1):
        x = m+j
        s = 4*j-1
        for rho in divisors(x*x):
            if (4*rho+p) % s == 0:
                fixed.update(q for q in divisors(x)
                             if rho % (q*q) == 0 and negative(q, p))
            if (4*rho+1) % s:
                continue
            a = rho//gcd(x, rho)
            d = rho//(a*a)
            u = x//(a*d)
            t = (4*rho+1)//s
            v = t*u-a
            assert a < v and gcd(u, v) == gcd(a, u) == 1
            assert p*t+1 == 4*d*a*v and x == u*a*d and rho == a*a*d
            # Any long orientation shortens to this list by the involution.
            for b in (a, v):
                y, z = u*b*d, b*b*d
                assert (4*y-p)*t == 4*z+1
                for q in divisors(y):
                    if z % (q*q) == 0 and negative(q, p):
                        w, r = y//q, z//(q*q)
                        assert w*w % r == 0
                        reflected.add(q)
    return sorted(fixed), sorted(reflected)


if __name__ == "__main__":
    prime = 2521
    assert next(q for q in range(2, prime) if negative(q, prime)) == 11
    direct, reverse = choices(prime)
    assert direct == [23, 29, 53]
    assert reverse == [17, 29, 43, 47, 53, 163]
    print("Direct", direct)
    print("Reflected", reverse)
