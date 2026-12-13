"""Run from the repository root with python3 -B scripts/scale_source.py.
No external packages. Explicit inverse enumeration across all prime sources.
"""
from itertools import permutations
from math import gcd, isqrt
from least_supplier import prime, triples

def divisors(n):
    for d in range(1,isqrt(n)+1):
        if n % d == 0:
            yield d
            if d*d != n:
                yield n//d

def candidates(m,b):
    for i,q in enumerate(((4*b-1)//m,4*b//(m+1),(isqrt(m*m+16*b)-m)//2)):
        D=4*b-q*m
        if q>=2 and D==q**i and q*b%D==0:
            yield q,q*b//D

def inverse(p):
    for tr in triples(p,4):
        for X,Y,Z in permutations(tr):
            if Y>Z: continue
            for t in divisors(gcd(Y,Z)):
                G=gcd(Y*Z,t*(Y+Z))
                m,b=t*(Y+Z)//G,Y*Z//G
                yield tr,X,Y,Z,t,m,b

def sources(p):
    for tr,X,Y,Z,t,m,b in inverse(p):
        for q,x in candidates(m,b):
            y,z=Y//t,Z//t
            assert 4*x*y*z==q*(x*y+y*z+z*x)
            if q!=p and prime(q):
                yield q,x,y,z,t,X

if __name__=="__main__":
    p=39769
    assert p%840==289 and prime(p)
    rows=list(inverse(p))
    print('target triples, ordered choices of lone fraction and scale, reduced residues',
          len(set(row[0] for row in rows)), len(rows), len(set(row[-2:] for row in rows)))
    print('smaller candidates after integrality',sorted({q for *_,m,b in rows
                                                         for q,x in candidates(m,b) if q<p}))
    print('all other prime sources',list(sources(p)))
    assert {q for q,*_ in sources(p)}=={587017}
    # Composite q=51 and rational scaling from q=1223 bypass the obstruction.
    for q,x,y,z,a,b in [(51,153,14,2142,2584985,1),(1223,1223*308*153//154,308,308*153,36189790,308)]:
        assert 4*x*y*z==q*(x*y+y*z+z*x)
        assert y*a==b*36189790 and z*a==b*5537037870
    print('sharpness controls verified')
