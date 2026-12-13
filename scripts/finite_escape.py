"""Check one square specialization without assuming simultaneous prime values."""
from math import isqrt, lcm, prod
from sympy import jacobi_symbol


def prime(n, base, factors):
    """Full multiplicative order n-1. Only factor entries up to 3341369 need trial division."""
    assert n - 1 == prod(factors)
    assert pow(base, n-1, n) == 1
    for q in set(factors):
        if q > 3341369:
            assert q == 1692040804273  # verified first in main
        else:
            assert q >= 2 and all(q % j for j in range(2, isqrt(q)+1))
        assert pow(base, (n-1)//q, n) != 1


def main():
    b = 11**2
    H = ((b-1)//2, (3*b+1)//4, (b*b+3)//4)
    T = (b-2, 3, b*b-b+3)
    L = lcm(840, 2*H[0]*T[0], 4*H[1]*T[1], 4*H[2]*T[2])
    p = b + 432*L
    Q = ((p-1)//(2*H[0]), (3*p+1)//(4*H[1]), (p*p+3)//(4*H[2]))
    prime(Q[0], 10, [2]*4+[3]*3+[7, 13, 17, 47, 103, 523])
    prime(Q[1], 29, [2]*5+[3]*5+[5, 17, 47, 103, 523])
    prime(Q[2], 41, [2]*6+[3]*4+[5, 13, 17, 19, 47, 103, 1599131, 3341369])
    prime(p, 11, [2, 2, 2, 3, 5, Q[0]])
    print('p', p, 'L', L)
    X = ((p-1)//2, p*((3*p+1)//4), (p*p+3)//4)
    for h, t, q, x, k in zip(H, T, Q, X, (0, 1, 0), strict=True):
        assert x == p**k*h*q and (4*x-p) % t == 0 and t % 4 == 3
        assert q % t == 1 and p % t == b % t
        assert all(jacobi_symbol(d, t) == 1 for d in range(1, h+1) if h % d == 0)
        assert jacobi_symbol(p, t) == 1
        print('h, T, Q', h, t, q)


if __name__ == '__main__':
    main()
