"""Check the determinant-two shears by exact arithmetic."""
from math import gcd
from least_supplier import prime


def trial(p, a, b, h, r, L, j=0):
    k, ell = (2*a*b-1)//h, (2*a*b+1)//r
    assert h*k == 2*a*b-1 and r*ell == 2*a*b+1
    s, e = r*k, 4*a*a*L-h*ell
    d, W = L*s-b*b, (p+s)//(4*a)
    assert 4*a*W == p+s and s*e == 4*a*a*d+1 and d > 0
    A = 1 + (W*pow(d,-1,k*k)-1)%(k*k) + k*k*j
    v = e*A-a
    if v <= 0 or W < A*d:
        return None
    t, remainder = divmod(W-A*d,k*k*v)
    if remainder:
        return None
    rp, hp = r+4*a*a*k*t, h+4*a*a*ell*t
    bp, Lp = b+2*a*k*ell*t, L+ell*ell*t
    sp, dp = rp*k, Lp*rp*k-bp*bp
    assert 2*a*bp-1 == k*hp and 2*a*bp+1 == rp*ell
    assert e == 4*a*a*Lp-hp*ell and dp == d+e*k*k*t
    assert p+sp == 4*A*a*dp and dp*v == e*W-a*d
    x,y,z = A*a*dp,A*v*dp,p*a*v*dp
    assert 4*x*y*z == p*(x*y+y*z+x*z)
    return W%d,A,t,(x,y,z)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    p = 322030801
    assert prime(p) and gcd(p,773984*840*374) == 1
    hit = trial(p,2,5,1,21,1)
    assert hit == (280,18,416,(81108504,10868539536,388889388053138704))
    for i in (0,1,100,10**10):
        t = 416+840*374*i
        n = 53457+773984*t
        assert n%840 == 1 and trial(n,2,5,1,21,1)[:3] == (280,18,t)
    print('Compensated shear', hit)
