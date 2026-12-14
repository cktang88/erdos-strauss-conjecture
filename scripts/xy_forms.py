"""Program C, milestone C3: the simplest Type I hits as representations p = xy+yz+zx.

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
from math import isqrt

from sympy import divisors, primerange


def main():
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
                assert Fraction(4, p) == Fraction(1, N)+Fraction(1, y1)+Fraction(1, z1)
                checked += 1
    print(f'p = 1 mod 4 below {a.bound}: {checked} representations with z even and '
          f'x = z-1 mod 2z, each an exact Erdos-Straus triple')


if __name__ == '__main__':
    main()
