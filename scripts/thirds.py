"""Search only 3/p, then transport its ratios. No 4/p solution is an input."""
from fractions import Fraction
from math import gcd
from least_supplier import prime
from reserve_cover import divisors


def thirds(p, count):
    """All reduced ratios for the first count positive r divisible by four above p/3.
    The search stops before r=p and takes p prime.
    """
    for j in range(1, count + 1):
        r = 4*(p//12+j)
        if r >= p:
            return
        t = 3*r-p
        for a0 in divisors(r):
            for b0 in divisors(r//a0):
                if gcd(a0, b0) != 1:
                    continue
                for a, b in ((a0,b0), (p*a0,b0), (a0,p*b0)):
                    if (a+b) % t:
                        continue
                    s = p*r//(a*b)
                    g = s*((a+b)//t)
                    u,v = a*g,b*g
                    assert 3*r*u*v == p*(r*u+r*v+u*v)
                    yield r, u, v, a, b, s


def moves(p, count, small=False):
    assert prime(p)
    for r, u, v, a, b, s in thirds(p, count):
        t = 3*r-p
        # Enumerate E and F with the prime p kept separate from the small factors.
        def divs(x):
            if x%p:
                yield from divisors(x)
            else:
                for d in divisors(x//p):
                    yield d
                    yield p*d
        for e in ([4] if small else divs(a)):
            if a%e or (3*e*s)%4:
                continue
            for f in divs(3*e*s//4):
                if (e*f-1)%t:
                    continue
                A, B = a//e, b*f
                w = 3*e*s//(4*f)
                assert (A+B)%t == 0
                h = w*((A+B)//t)
                x,y,z = 3*r//4, h*A, h*B
                assert 4*x*y*z == p*(x*y+x*z+y*z)
                assert 1/Fraction(p)+1/Fraction(u)+1/Fraction(v) == (
                    1/Fraction(4*x)+1/Fraction(y)+1/Fraction(z))
                yield t, (e,f), (r,u,v), (x,y,z)


if __name__ == '__main__':
    for p in (1201, 2521, 322030801, 16267729, 729242089, 1232993689, 1642843129,
              2494340809):
        print(p, next(moves(p, 100), None))
    assert (35, (4,9), (107343612,987792699008676,7120996793206186869),
            (80507709,740744626116706,192240987454551100554)) in moves(322030801, 3, True)
