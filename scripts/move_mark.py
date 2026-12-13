"""The sharp changed-offset example. Run from the repository with SymPy."""
from math import gcd

from sympy import divisors, factorint, isprime


def main():
    p, q, z = 281335321, 67, 4
    assert isprime(p) and isprime(q) and p % 840 == 1
    assert pow(q, p//2, p) == p-1 and q == 15*z+7
    w = p//4
    for t in (3, 7, 11, 15):
        x = (p+t)//4
        assert all((4*r+1) % t and (t == 15 or (x+r) % t)
                   for r in divisors(x*x))
    u0 = 5*z+3
    s = 4*u0-1
    u, v, F = u0+2*q, 12*z+6, 112*z+55
    for Y in (w+u0, w+u):
        assert Y % q == 0 and Y % (q*q) != 0
        print(Y, factorint(Y))
    assert s == u0+q+1 and gcd(w, q) == 1
    # Direct, fixed Type II and fixed Type I, with no bound on divisors.
    assert all((p+4*r) % s for r in divisors(u0*u0))
    assert all((w+u0+r) % s and (4*r+1) % s for r in divisors((w+u0)**2))
    assert gcd(w, q*F) == 1 and (w+u) % (q*F) == 0
    assert 4*u*v == q*F+u+v and 4*u <= p
    print("New offset and input", 4*u-1, q*F)


if __name__ == '__main__':
    main()
