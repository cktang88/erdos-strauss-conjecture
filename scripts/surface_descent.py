"""Pell orbit, composite-root control and convergent search for cofactor 7."""
from math import gcd, isqrt
from sympy.solvers.diophantine.diophantine import diop_DN


def candidates(c):
    """Look for X² - D B² = -7k with k | c = kH."""
    D = 1936*c*c-539
    a0 = isqrt(D)
    a, m, d = a0, 0, 1
    x, y, xx, yy = 1, 0, 0, 1
    for i in range(1350):
        xx, x = x, a*x+xx
        yy, y = y, a*y+yy
        if y.bit_length() > 1800:
            break
        m = a*d-m
        d = (D-m*m)//d
        a = (a0+m)//d
        if i % 2 or d % 7 or 7*c % d:
            continue
        k, H = d//7, 7*c//d
        assert x*x-D*y*y == -7*k
        for X in (x, -x):
            A, rem = divmod(X+44*c*y, 7)
            B = y
            if rem or (A+2*B) % 7 or gcd(A, 11*B) != 1 or (A*A*H-3) % 7:
                continue
            L, rem = divmod(88*H*A*B-1, 7)
            assert not rem and L*k == A*A+11*B*B
            yield L, H, k, A, B


def main():
    L, H, k, A, B = next(candidates(6))
    assert (H, k, A % 7, B % 7) == (6, 1, 5, 1)
    U, V = diop_DN(69157, 1)[0]
    assert U*U-69157*V*V == 1 and U % 7 == 1 and V % 7 == 0
    print('Seed and unit', A, B, U, V)
    h, r, s = 132*A*B, 264*A*A, 2904*B*B
    assert 4*h-1 == 7*L and h*h % r == h*h % s == 0 and r*s == 44*h*h
    q = 2972033
    w = L//q
    assert q*w == L and gcd(q, w) == 1
    # Mixed root at the two coprime parts, retaining p = 4 mod 7.
    p = (-4*s + 4*(s-r)*w*pow(w, -1, q)) % L
    p += L*((4-p)*pow(L, -1, 7) % 7)
    assert p % 7 == 4 and (p*p+44) % L == 0
    assert (p+4*r) % L and (p+4*s) % L
    X = U*A + V*(77*B-264*A)
    Y = U*B + V*(264*B-7*A)
    assert gcd(L, X*X+11*Y*Y) == 1
    count = 0
    for c in range(3, 18000):
        if c % 7:
            for L, *_ in candidates(c):
                assert pow(2, L-1, L) != 1
                count += 1
    print('Composite candidates by base 2', count)


if __name__ == '__main__':
    main()
