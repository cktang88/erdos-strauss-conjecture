"""Evaluate both mixed coordinates of the first split negative seed."""
from collections import Counter
from math import isqrt

from sympy import divisors, factorint, isprime

from large_g import first_rescue
from norm_switch import targets
from probe import divisors_of_square, early, primes_below


def coords(p):
    for y in range(1,isqrt(p//2)+1):
        x = isqrt(p-y*y)
        if x*x+y*y == p:
            return x,y
    raise AssertionError(p)


def forms(p,q):
    x,y = coords(p)
    a,b = coords(q)
    assert a*x > b*y
    out = set()
    for v,w in ((a*x,b*y),(a*y,b*x)):
        minus,plus = abs(v-w),v+w
        assert 0 < minus <= plus and plus**2 <= p*q
        assert pow(minus*plus,p//2,p)==p-1
        for r in factorint(minus*plus):
            if pow(r,p//2,p) == p-1:
                assert isprime(r) and pow(r,q//2,q)==q-1 and r!=q and r>=11
                out.add(r)
    return sorted(out)


def witness(p,d):
    for u in range(1,(p-1)//(4*d)+1):
        for s,w in targets(p,d,u):
            assert s*w==p*p+4*d*u*u and (s+p)%(4*d*u)==0
            return d,u,s
    return None


def run():
    rows = Counter()
    printed = set()
    for p in primes_below(10**7):
        if early(p) or any((4*d+1)%15==0 for d in divisors_of_square((p+15)//4)):
            continue
        q = next(q for q in range(5,p,4) if isprime(q) and pow(q,p//2,p)==p-1)
        rs = forms(p,q)
        assert rs and 4*max(rs)<p
        candidates = [r for r in rs if witness(p,r)]
        rows[p%5,'inputs'] += 1
        rows[p%5,'mixed hit'] += bool(candidates)
        rows[p%5,'distinct'] += len(rs)>=2
        if not candidates:
            seed = witness(p,q)
            rows[p%5,'both miss'] += seed is None
            if seed is None:
                a,b = coords(q)
                x,y = coords(p)
                product = q*(a*x+b*y)*(a*x-b*y)*(a*y+b*x)*abs(a*y-b*x)
                more = next((d for d in divisors(product)
                             if 4*d<p and pow(d,p//2,p)==p-1 and witness(p,d)), None)
                if more is None:
                    rows[p%5,'product miss'] += 1
                    smooth = {1}
                    for ell in factorint(product):
                        for d in list(smooth):
                            while 4*ell*d < p:
                                d *= ell
                                smooth.add(d)
                    negative = [d for d in smooth if pow(d,p//2,p)==p-1]
                    assert all(witness(p,d) is None for d in negative)
                    print('Full support miss', p,q,rs,product,len(negative),first_rescue(p))
            if seed is None and p%5 not in printed:
                print('Miss p, q, coords(p), coords(q), mixed primes, Type II',
                      p,q,coords(p),coords(q),rs,first_rescue(p))
                printed.add(p%5)
    print(sorted(rows.items()))


if __name__ == '__main__':
    run()
