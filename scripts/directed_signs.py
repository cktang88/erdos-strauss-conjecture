"""Check two assertions about stages by exact enumeration, with Python integers."""
from math import gcd, lcm
from least_supplier import triples

def factors(n):
    q = 2
    while q*q <= n:
        while n % q == 0:
            yield q
            n //= q
        q += 1 + (q > 2)
    if n > 1:
        yield n

def closure(n):
    while True:
        m = lcm(n, *(q-1 for q in factors(n)))
        if n == m:
            return n
        n = m

def negatives(p, stage):
    return [q for q in factors(stage) if pow(q, p//2, p) == p-1]

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    p = 2521
    B = p*65520
    T = list(triples(p,4))
    assert closure(B) == B and not negatives(p,B)
    assert len(T) == 9 and B % 10 == B % 16 == 0
    assert not any(B*q % lcm(*t) == 0 for t in T for q in (11,17))
    L = B*11*17
    t = (748,4004,42899857)
    assert t in T and L % lcm(*t) == 0 and negatives(p,L) == [11,17]
    assert gcd(*t) == 11 and [n%17 for n in t] == [0,9,0]
    p = 51769
    T = list(triples(p,4))
    assert len(T) == 48 and negatives(p,closure(p)) == [89,179]
    for k in (1,2):
        rows = [t for t in T if sum(n%p == 0 for n in t) == k]
        assert min(len(negatives(p,closure(lcm(*t)))) for t in rows) == 3
    print("The two orders at 2521 and the minima at 51769 are verified.")
