"""Independent exact arithmetic checks. Run with Python 3.10 or newer."""

from fractions import Fraction
from math import isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def check(n, triple):
    x, y, z = triple
    assert 0 < x < y < z and 4*x*y*z == n*(x*y+x*z+y*z)
    assert sum(Fraction(1, w) for w in triple) == Fraction(4, n)


def check_rectangle():
    # Suro-One revision 2ee8a7e, simple_proof.py. The branch 4 | n cannot apply.
    n = 12853**2
    assert n == 165199609 and prime(12853) and n % 840 == 169
    for i in range(1000):
        x = (n + 3)//4 + i
        r = 4*x - n
        y0 = (n*x + r - 1)//r + 1
        for y in range(y0, y0 + 1000):
            d = r*y - n*x
            assert d > 0 and n*x*y % d != 0
    x = (n+1)//2
    assert 4*x*(n*x)*(n*n*x) != n*(x*n*x + x*n*n*x + (n*x)*(n*n*x))
    triple = 41299906, 454848554864164, 120723104252648556322105076
    check(n, triple)
    x, y, _ = triple
    assert x - (n+3)//4 == 3 and y - (n*x+14)//15 - 1 == 1712
    print("All 1,000,000 cells fail at 165199609. A valid triple has offsets (3, 1712).")


def jacobi(a, odd):
    assert odd > 0 and odd % 2
    a %= odd
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if odd % 8 in (3, 5):
                sign = -sign
        if odd % 4 == a % 4 == 3:
            sign = -sign
        a, odd = odd % a, a
    return sign if odd == 1 else 0


def check_square():
    # Pyle, 10.5281/zenodo.24637806, Section 4. Only exclude the range to 159.
    p = 763056885361
    factors = 79, 127, 19013677
    assert prime(p) and p % 840 == 1
    assert (p+3)//4 == 79*127*19013677
    assert all(prime(q) and q % 3 == 1 for q in factors)
    assert all(jacobi(p, a) == 1 for a in range(3, 160, 4))
    # ESC.square_shift_symbol now rules out every one of those offsets.
    n = p*p
    x = (n+179)//4
    b, d = n*x, 3*p
    assert b*b % d == 0
    check(n, (x, (b+d)//179, (b+b*b//d)//179))
    print("Pyle's square passes the Tier 3 filter, excludes shifts through 159 and works at 179.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This check uses assertions. Run without -O.")
    check_rectangle()
    check_square()
