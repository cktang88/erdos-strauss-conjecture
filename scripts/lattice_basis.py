"""Determinant-p binary starts and a ternary lattice obstruction. Standard Python."""
from math import isqrt, gcd
from least_supplier import triples, square_divisors, prime
from mixed_frame import output, products


def starts(p, bound):
    """Try binary bases of determinant p before choosing a sign or an A."""
    for d in range(1, bound+1):
        for x in range(1, bound+1):
            c, rem = divmod(p+x*x, d)
            if rem:
                continue
            for k in range(1, bound+1):
                s, W = x*x+d*k*k, c+k*k
                if W%4 or gcd(k,x) != 1:
                    continue
                for a in range(1,W//4+1):
                    if W%(4*a) or (4*a*a*d+1)%s:
                        continue
                    A = W//(4*a)
                    j = pow(k,-1,x) if x > 1 else 1
                    l = (k*j-1)//x
                    b, L = j*x+l*k*d, j*j+l*l*d
                    assert k*j-l*x == 1 and p+s == W*d and s*L == d+b*b
                    P,T = output(s,a,b,L,A)
                    assert P == p
                    yield (d,x,c,k,a,A), T


def obstruction(p):
    """Eliminate all ternary bases for which the complement of a unit vector
    represents none of the returned integers. Only valid when the bound passes."""
    solutions = list(triples(p,4))
    cases = 0
    possibles = set()
    for X in {X for row in solutions for X in row}:
        s = 4*X-p
        for n,_ in products(p,X):
            for a in square_divisors(X):
                if n%(a*a) or (X*a)%n:
                    continue
                d, A = n//(a*a), X*a//n
                W = 4*a*A
                assert W*d == p+s
                bound = isqrt(W*s//p)
                assert 2*bound < W
                cases += 1
                for k in range(1,bound+1):
                    r = s-k*k*d
                    if r >= 0 and isqrt(r)**2 == r:
                        possibles.add((d,k,isqrt(r)))
    return len(solutions), cases, possibles


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert ((11,8,115,5,35,1),(385,1364,57335740)) in starts(1201,11)
    assert ((47,8,55,1,7,2),(658,14946,131876031)) in starts(2521,47)
    assert 47*55-8**2 == 22*115-3**2 == 2521 and prime(2521)
    assert pow(47*115,1260,2521) == 1
    n,m,rows = obstruction(2521)
    assert (n,m) == (9,12)
    assert rows == {(47,1,8),(11,5,14),(19,3,62),(11,27,74),(47,23,180)}
    assert all(d*22 < 2521 and d%22 for d,k,x in rows)
    assert obstruction(3361)[2] == set()
    print('Binary starts and lattice controls passed.',n,m,sorted(rows))
