"""A forward construction at (L,t)=(3,2) and exhaustive controls. No -O."""
from math import gcd, isqrt
import sys

from least_supplier import prime, square_divisors, triples
from mixed_frame import products


def from_input(p, b):
    """Use only p and the chosen lift. The search here takes d prime."""
    assert prime(p) and p % 24 == b*b % 12 == 1
    N = (3*p+b*b)//4
    for d in square_divisors(N):
        if d*d > 4*p or N % d or d % 3 != 2 or not prime(d):
            continue
        assert d % 2 and pow(d, p//2, p) == p-1
        W = (N//d+1)//3
        s = (b*b+4*d)//3
        assert 3*s == b*b+4*d and p+s == 4*W*d
        for a in square_divisors(W):
            if W % a or ((a*b)**2-1) % s:
                continue
            A = W//a
            assert (A+p*a) % s == 0
            v = (A+p*a)//s
            x, y, z = A*a*d, A*v*d, p*a*v*d
            assert 4*x*y*z == p*(x*y+x*z+y*z)
            yield (s, a, b, d, A), (x, y, z)


def all_rows(p, xs):
    """Every factorization, including composite d, for all possible first terms."""
    for x in xs:
        s = 4*x-p
        for n, _ in products(p, x):
            for a in square_divisors(x):
                if n % (a*a) or x*a % n:
                    continue
                d = n//(a*a)
                assert x % (a*d) == 0
                B = 3*s-4*d
                if B >= 0 and isqrt(B)**2 == B:
                    b = isqrt(B)
                    assert gcd(s, 2) == 1 and ((a*b)**2-1) % s == 0
                    yield s, a, b, d, x//(a*d)


def splits(p):
    """All positive unordered splits for a prime p = 1 mod 24."""
    M = (p-1)//4
    for i in range(1, M//2+1):
        j = M-i
        n = p+12*i*j
        c = isqrt(n)
        if c*c == n:
            assert i % 2 == j % 2 == 0
            yield i,j,c


def norms(n):
    """All nonnegative representations of n by the binary norm."""
    for y in range(isqrt(n//3)+1):
        r = n-3*y*y
        if isqrt(r)**2 == r:
            yield isqrt(r),y


def sources(p, T, S):
    def negative(n):
        return {q for q in square_divisors(n) if prime(q) and pow(q, p//2, p) == p-1}

    common = {q for x,y,z in T for q in negative(gcd(gcd(x,y),z))}
    neighbors = {q for _,_,c in S for n in (c-1,c,c+1) for q in negative(n)}
    # Independent signs of x,y,u,v only interchange the two absolute values.
    entries = {abs(n) for x,y in norms((p+3)//4) for u,v in norms((3*p+1)//4)
               for n in (3*y-u,3*y+u,v-x,v+x)}
    matrix = {q for n in entries for q in negative(n)}
    if p == 67369:
        assert entries == {55,299,29,189}
        assert neighbors == {73,199,9533,1709} and not common & neighbors
        assert matrix == {29} and matrix & common == {29}
    if p == 695689:
        assert entries == {41,61,1,833} and not matrix
        assert neighbors & common == {13}
        assert len(T) == 88 and (p+4*81) % (4*18-1) == 0


def check(p):
    M = p//4
    assert prime(p) and p % 24 == 1
    assert all(d % 3 == 1 for n in (M+1, 3*M+1)
               for d in square_divisors(n) if n % d == 0)
    T = list(triples(p, 4))
    xs = {x for t in T for x in t}
    assert min(4*x-p for x in xs) > 11
    assert not list(all_rows(p, xs))
    S = list(splits(p))
    assert S
    sources(p, T, S)
    # p+s = c²-r² would give x = UV with U+V=c.
    cuts = {(c,x,(c-isqrt(c*c-4*x))//2) for _,_,c in S for x in xs
            if c*c >= 4*x and isqrt(c*c-4*x)**2 == c*c-4*x}
    if p == 9601:
        assert cuts == {(353,2422,7)}
    if p == 67369:
        assert not cuts
        assert S == [(462,16380,9533),(7660,9182,29053)]
    # Try both parts, their halves, the consecutive factors of (c²-1)/4
    # and the gcds. Test the two Type II orientations and Type I.
    H = {h for i,j,c in S for h in (
        i,j,i//2,j//2,(c-1)//2,(c+1)//2,
        gcd(i,j),gcd(i,c-1),gcd(i,c+1),gcd(j,c-1),gcd(j,c+1))}
    def succeeds(h):
        x = M+h
        return (x in xs or any((p+4*r) % (4*h-1) == 0 for r in square_divisors(h)))
    print(p, len(T), len(xs), len(S), sorted(h for h in H if succeeds(h)))
    return [h for h in H if succeeds(h)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p, target in [(225289, (143,31,5,101,18)),
                      (2457529, (47,66,5,29,321)),
                      (124138249, (207,16022,5,149,13))]:
        witnesses = dict(from_input(p, 5))
        assert target in witnesses
        print(p, target, witnesses[target])
    # For the two complementary controls the surviving prime can serve as d.
    for p,s,q,a,A in [(67369,375,29,292,2), (695689,19,13,17,787)]:
        assert p+s == 4*A*a*q and (4*a*a*q+1) % s == 0
        assert (A+p*a) % s == 0
        v = (A+p*a)//s
        x,y,z = A*a*q, A*v*q, p*a*v*q
        assert 4*x*y*z == p*(x*y+x*z+y*z)
    check(9601)
    check(21169)
    check(28921)
    assert not check(67369)
    if "--extended" in sys.argv:
        check(695689)
