"""Program C, milestone C3: a family of Type II hits as representations p = xy+yz+zx.

The first QuickII test with r = a^2 asks for t | p+4a^2 with t = -1 (mod 4a).
Writing p+4a^2 = XY, z = 2a, x = X-z, y = Y-z gives p = xy+yz+zx, and the
congruence becomes x = z-1 (mod 2z). With (A, B, C) = (x+z, z, y+z) these
representations are binary quadratic forms with AC - B^2 = p.

For every p = 1 (mod 4) below --bound, this enumerates the representations with
z even and y >= 1, keeps those with x = z-1 (mod 2z), and checks that each gives
an exact Erdos-Straus triple. Finite computation only. Requires SymPy.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt

from sympy import divisors, isprime, primerange


# (determinant, passing form, failing form). The last input is composite.
FORM_PAIRS = (
    (8803369, (2171, 6, 4055), (2363, 570, 3863)),
    (1001547692209, (636607, 2, 1573259), (1027415, 461866, 1182451)),
    (100001296903369, (3215983, 4, 31095095), (3285143, 1386844, 31025935)),
    (6207601, (1415, 2, 4387), (1475, 418, 4327)),
)


def matrix_controls():
    """Check that the unmarked matrix measurements cannot decide the congruence."""
    for n, hit, miss in FORM_PAIRS:
        for A, B, C in (hit, miss):
            assert B > 0 and B % 2 == 0 and 2*B <= A <= C
            assert A*C-B*B == n and gcd(A,B,C) == 1
            assert A+C == hit[0]+hit[2]
        for diagonal in (0, 2):
            assert (hit[diagonal]+1) % (2*hit[1]) == 0
            assert (miss[diagonal]+1) % (2*miss[1]) != 0


def square_control():
    """One square with no short Type II hit and no powerful integer in the shift window."""
    Q = 2521
    assert Q % 840 == 1 and isprime(Q)
    n, M = Q*Q, Q*Q//4
    assert isqrt(M//3) == 727
    for i in range(1, isqrt(M//3)+1):
        t, x = 4*i-1, M+i
        assert all((n+4*d) % t for d in divisors(i*i))
        assert all((x+d) % t for d in divisors(x*x))
    # Every powerful number is a² b³. Test the first such product above n
    # for each b, even allowing b that are not squarefree.
    top = n+isqrt(4*n//3)
    assert top-n == 2911
    b = 1
    while b**3 <= top:
        a = 1+isqrt(n//b**3)
        assert a*a*b**3 > top
        b += 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    matrix_controls()
    square_control()
    ap = ArgumentParser()
    ap.add_argument('--bound', type=int, default=20000)
    a = ap.parse_args()
    checked = 0
    for p in primerange(5, a.bound):
        if p % 4 != 1:
            continue
        for z in range(2, isqrt(p)+2, 2):
            h = z//2
            for X in divisors(p+z*z):
                x, y = X-z, (p+z*z)//X-z
                if x < 1 or y < 1:
                    continue
                assert x*y+y*z+z*x == p
                if (x-(z-1)) % (2*z):
                    continue
                t = X
                assert (t+1) % (4*h) == 0
                i = (t+1)//4
                N, d = p*i, h*h
                assert (N+d) % t == 0 and (N+N*N//d) % t == 0
                y1, z1 = (N+d)//t, (N+N*N//d)//t
                assert y1 % p != 0 and z1 % p == 0 and N % p == 0
                assert Fraction(4, p) == Fraction(1, N)+Fraction(1, y1)+Fraction(1, z1)
                checked += 1
    print(f'p = 1 mod 4 below {a.bound}: {checked} representations with z even and '
          f'x = z-1 mod 2z, each an exact Erdos-Straus triple')


if __name__ == '__main__':
    main()
