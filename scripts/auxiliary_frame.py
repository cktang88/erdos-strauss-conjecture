"""Finite check of the auxiliary norm obstruction. Standard Python, no -O."""
from math import isqrt

from least_supplier import square_divisors, triples


def divisors(n):
    return (d for d in square_divisors(n) if n % d == 0)


def witnesses(p, x, length):
    s = 4*x - p
    for d in divisors(x):
        r = length*s - d
        if r < 0 or isqrt(r)**2 != r:
            continue
        for b in {isqrt(r), -isqrt(r)}:
            for g in divisors(2*x//d):
                if g % 2 == 0 and (g*b-1) % s == 0:
                    yield s, b, d, g, 2*x//(g*d)


def dot(u, w):
    return sum(a*b for a, b in zip(u, w, strict=True))


def check_frame(u, w, g, t):
    s, b = dot(u,u), dot(u,w)
    d = s*dot(w,w)-b*b
    assert s%4 == 3 and d > 0 and g%2 == 0 and (g*b-1)%s == 0
    p = 2*t*g*d-s
    k = tuple((b+g*d)//s*a-c for a,c in zip(u,w))
    v = tuple((1-g*b)//s*a+g*c for a,c in zip(u,w))
    r = tuple(a-2*t*c for a,c in zip(u,k))
    z = tuple(-p*c for c in v)
    assert dot(u,r) == dot(u,z) == dot(r,z) == -p
    assert all(dot(a,a)%4 == 3 for a in (u,r,z))
    X,Y,Z = ((dot(a,a)+p)//4 for a in (u,r,z))
    assert 4*X*Y*Z == p*(X*Y+Y*Z+Z*X)
    return p, X, Y, Z


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions enabled")
    assert check_frame((3,3,2,1),(1,0,1,-1),6,4) == (2521,636,69748,131876031)
    assert check_frame((9,7,5,2),(1,1,0,0),10,7) == (8521,2170,116312,707924680)
    rows = list(triples(8521,4))
    assert len(rows) == 52
    choices = {x for row in rows for x in row}
    assert not any(t for x in choices for t in witnesses(8521,x,3))
    print("Both frames checked.",len(rows),"solutions and",len(choices),"denominators checked at 8521.")
