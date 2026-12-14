"""Exact comparisons on specified inputs. A mixed row can be built without a solution search."""
from math import gcd, isqrt

from least_supplier import prime, square_divisors, triples


def output(s, a, b, length, A):
    """The signs of 2ab at different prime powers of s need not agree."""
    d = length*s-b*b
    p = 4*A*a*d-s
    assert min(s, a, d, A, p) > 0 and ((2*a*b)**2-1) % s == 0
    assert (A+p*a) % s == 0
    h = d*((A+p*a)//s)
    x, y, z = A*a*d, A*h, p*a*h
    assert 4*x*y*z == p*(x*y+x*z+y*z)
    return p, (x,y,z)


def products(p, x):
    """All products N at one row, plus every admissible split N = D R."""
    s = 4*x-p
    assert s > 0
    ds = square_divisors(x)
    for n in ds:
        if (4*n+1) % s:
            continue
        pairs = {(D,n//D) for D in ds if n % D == 0 and (2*D+1) % s == 0}
        assert all((2*R-1) % s == 0 for _,R in pairs)
        yield n, pairs


def small_lengths(p, x):
    """Exhaust mixed and conventional choices at L from one through three."""
    s = 4*x-p
    # N = a²d divides x², and x = A a d forces a | x.
    for n, _ in products(p, x):
        for a in square_divisors(x):
            if n % (a*a) or (x*a) % n:
                continue
            d = n//(a*a)
            for length in range(1,4):
                r = length*s-d
                if r < 0 or isqrt(r)**2 != r:
                    continue
                b = isqrt(r)
                assert ((2*a*b)**2-1) % s == 0
                yield s,a,b,length,x//(a*d)


def recover(p, x, D, R):
    """Construct both triples using the two gcds in HalfPivot.peel."""
    s = 4*x-p
    assert x*x % (D*R) == (2*D+1) % s == (2*R-1) % s == 0
    g = gcd(D, x)
    a, U = D//g, x//g
    m = g//a
    L = gcd(U, R)
    F, A = R//L, U//L
    d = m*L//F
    assert (a*a*m, L*F, a*m*L*A, F*d) == (D,R,x,m*L)
    h = m*((2*L*A+p*a)//s)
    k = d*((A+p*a*F)//s)
    mid = 2*x, h*2*L*A, h*p*a
    out = x, k*A, k*p*a*F
    for num, (u,v,w) in [(2,mid), (4,out)]:
        assert num*u*v*w == p*(u*v+v*w+w*u)
    return mid, out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for row in ((3361,841,1,29),(322030801,80507713,127,4433*1651)):
        print(row, recover(*row))
    ts = list(triples(2521,4))
    assert len(ts) == 9
    assert not any(pairs for x in {v for t in ts for v in t}
                   for _, pairs in products(2521,x))
    assert output(23,3,4,3,4) == (2521,(636,69748,131876031))
    p, xyz = output(75,53,4,1,7)
    assert p == 87481 and prime(p) and xyz[0] == 21889
    assert list(products(p, xyz[0])) == [(53*53*59, set())]
    # A conventional witness here must satisfy a^2*d = n and a*d | x.
    n, x = 53*53*59, xyz[0]
    choices = [a for a in square_divisors(x) if n % (a*a) == 0 and x*a % n == 0]
    assert choices == [53]
    c = pow(2*53,-1,75)
    assert min(c,75-c) == 29 and (29*29+59) == 12*75
    assert 2*53*4 % 75 == 49
    print('Mixed signs at 87481', xyz)
    p = 225289
    ts = list(triples(p,4))
    xs = {x for t in ts for x in t}
    assert len(ts) == 53 and len(xs) == 133
    assert [w for x in xs for w in small_lengths(p,x)] == [(375,2,31,3,172)]
    assert (2*2*31) % 375 not in (1,374)
    assert output(375,2,31,3,172) == (p,(56416,33906016,88821539984))
    print('Only mixed signs at lengths 1–3 for',p)
    for p in (1201,2521,18481):
        xs = {x for t in triples(p,4) for x in t}
        starts = set()
        for x in xs:
            for s,a,b,length,A in small_lengths(p,x):
                if length != 1 or a < 2 or b == 0:
                    continue
                r, rem = divmod(s,2*a*b-1)
                if rem == 0 and r > 1:
                    assert (2*a*b+1) % r == 0 and (r-p-2*a*(b%2)) % (4*a) == 0
                    starts.add((s,a,b,r))
        assert starts == ({(623,3,15,7)} if p == 18481 else set())
    for m in (2,3,11,840):
        b = 4*m+1
        s = 4*m*m*b*b-1
        d = s-b*b
        c = 2*m*b*b
        assert c == pow(2*m,-1,s) and 2*c < s and c*c+d == (b*b+1)*s
        assert 4*m*m*d+1 == s*(4*m*m-1) and 4*m*m-1 < s
        p, _ = output(s,m,b,1,1)
        assert p % b == 2 and gcd(p, 4*m*d*b) == 1
