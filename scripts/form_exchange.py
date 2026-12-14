"""Generate reduced Gram matrices from input primes and test the transfer controls. No -O."""
from math import isqrt
from least_supplier import prime,square_divisors
from mixed_frame import output
def seeds(p,L):
    N=p*L
    for ell in range(3,isqrt(4*N//3)+1,2):
        if prime(ell) and pow(ell,p//2,p)==p-1:
            for b in range(ell//2+1):
                if (N+b*b)%ell==0:yield ell,b
def forms(p,L):
    N=p*L
    for ell,c in seeds(p,L):
        for F in range(1,isqrt(4*N//3)//ell+1):
            U=F*ell
            for r in {c,-c%ell}:
                for b in range(r,U//2+1,ell):
                    if (N+b*b)%U: continue
                    V=(N+b*b)//U
                    if V>=U:yield ell,c,F,U,b,V
def test(p,L,U,b,V):
    for q,d in [(U,V),(V,U)]:
        if (q+1)%(4*L): continue
        H=(q+1)//(4*L);s=(d+b*b)//L
        assert L*s==d+b*b
        for a in square_divisors(H):
            if H%a or (4*a*a*d+1)%s:continue
            out=output(s,a,b,L,H//a)
            assert out[0]==p
            yield a,H//a,s,out[1]
def starts(p):
    for L in (1,2,3):
        for ell,c,F,U,b,V in forms(p,L):
            for a,A,s,T in test(p,L,U,b,V):
                yield L,ell,c,F,U,b,V,a,A,s,T
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    for p in (1201,2521,3361,3889,8521,18481,87481,225289):
        print(p,next(starts(p),None))
    assert next(starts(132721),None) is None
    assert (11,4) in seeds(132721,1)
    assert (132721+18**2)//11 == 12095
    assert any(a==54 and A==56 for a,A,s,T in test(132721,1,11,18,12095))
    assert next(starts(225289))[:10] == (3,41,10,4,164,31,4127,2,172,375)
