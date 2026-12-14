"""Positive and negative checks of the primitive pair-product criterion."""
from fractions import Fraction as F
from math import gcd
from vieta_orbits import balanced, candidates, integral, valuation
from least_supplier import triples


def primitive(p, S):
    """Return the primitive data of a balanced center, or None on rejection."""
    assert S == balanced(p, S)
    V = [valuation(p, x) for x in S]
    if V.count(1) != 1 or max(V) != 1 or any(valuation(2, x)<0 for x in S):
        return
    i = V.index(1)
    x,y,z = S[i:]+S[:i]
    h,k = 1-valuation(p,y), 1-valuation(p,z)
    if gcd(h,k) != 1:
        return
    W = []
    for t in (y*z, x*z, x*y):
        m = t/F(p)**valuation(p,t)
        if m.denominator != 1:
            return
        W.append(int(m))
    g = gcd(gcd(W[0], W[1]), W[2])
    a,b,c = (w//g for w in W)
    while h != k:
        if h > k:
            b,c,h,k = c,b,k,h
        q,rem = divmod((b+p**(k-h)*c)**2, a)
        assert rem == 0
        a,b,h,k = b,q,h,k-h
    assert h == 1 and (a+p*(b+c))**2 == 16*g*a*b*c
    assert gcd(a,b*c)==gcd(b,c)==1
    if g%(b*c):
        return
    m = gcd(a,b+c)
    u,v = a//m, (b+c)//m
    assert m%u==0
    d = m//u
    r,rem = divmod(u+p*v,4*b*c)
    assert rem==0 and gcd(u,v)==1 and u*v%2==1
    return b,c,u,v,d,r


def odd_prime_power(n):
    while n%2==0:
        n//=2
    q=3
    while q*q<=n:
        if n%q==0:
            while n%q==0:
                n//=q
            return n==1
        q+=2
    return True


if __name__=='__main__':
    count=forced=0
    for p in (17,73,1201,2521,3049,4561,8929,39769,69001):
        for t in triples(p,4):
            S = balanced(p,t)
            b,c,u,v,d,r = primitive(p,S)
            assert min(u,v)==1
            rec = (p*b*c*r,d*u*c*r,d*u*b*r) if u==1 else (b*c*r,p*d*v*c*r,p*d*v*b*r)
            assert sorted(rec)==list(t)
            count+=1
            forced+=odd_prime_power(b+c)
    print(count, 'integral representatives recovered,', forced, 'with single odd prime support or less')
    p=1201
    S = balanced(p,(F(1806304,11),2068,352))
    b,c,u,v,d,r = primitive(p,S)
    assert (sorted((b,c)),u,v,d,r)==([8,47],11,5,1,4)
    assert not integral(p,S)
    print(list(candidates(p,S)))
