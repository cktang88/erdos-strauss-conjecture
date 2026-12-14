"""Exact controls for the real and p-adic Markov orbit descent."""
from fractions import Fraction as F
from least_supplier import triples, prime

def valuation(p, r):
    def order(n):
        e=0
        while n%p==0:
            e+=1
            n//=p
        return e
    return order(r.numerator)-order(r.denominator)


def jump(p,S,i):
    t=4*S[i]/p-1
    assert t>0
    return tuple(x/t if j==i else x*t for j,x in enumerate(S))


def balanced(p,S):
    S=tuple(map(F,S))
    assert all(x>0 for x in S) and sum(1/x for x in S)==F(4,p)
    while 2*min(S)<p:
        S=jump(p,S,S.index(min(S)))
    return S


def candidates(p,S):
    assert S==balanced(p,S)
    V=[valuation(p,x) for x in S]
    while min(V)<0:
        if V.count(1)!=1 or max(V)>1:
            return
        S=jump(p,S,V.index(1))
        W=[valuation(p,x) for x in S]
        if sum(min(w,0) for w in W)<=sum(min(v,0) for v in V):
            return
        V=W
    if sorted(V)==[0,0,1]:
        yield S
        yield jump(p,S,V.index(1))


def integral(p,S):
    return [s for s in candidates(p,S) if all(x.denominator==1 for x in s)]

if __name__=='__main__':
    for p in (17,73,1201,2521,3049,4561,8929,39769,69001):
        centers=set()
        for t in triples(p,4):
            S=balanced(p,t)
            assert integral(p,S)==[t]
            key=tuple(sorted(S))
            assert key not in centers
            centers.add(key)
            if min(valuation(p,x) for x in S)>=0:
                assert p==8929
        print(p,len(centers),'integral triples recovered')
    u=47
    p=4*u*u+2*u-1
    assert prime(p)
    s=2*u+1
    S=(F(p*u*(u+1),s),F(s*u),F(s*(u+1)))
    assert integral(p,S)==[(u*(u+1),p*u,p*(u+1))]
    p=5
    S=(F(260,93),F(26,5),F(4))
    assert [valuation(p,x) for x in S]==[1,-1,0]
    assert len(list(candidates(p,S)))==2 and not integral(p,S)
