"""Test a direct use of the forced matrices and all decreasing row/column moves."""
from math import isqrt, lcm
from reserve_cover import divisors
from thirds import moves


def initial(p):
    # For fixed E,F, the product qt and sum of squares of q,t are known.
    for e in (1,2,4):
        N = e*e*p+2
        for E in range(1, isqrt(N)+1):
            for F in range(1, isqrt(N-E*E)+1):
                prod = E*F-1
                ss = N-E*E-F*F
                if ss < 2*prod:
                    continue
                plus,minus = isqrt(ss+2*prod),isqrt(ss-2*prod)
                if plus*plus != ss+2*prod or minus*minus != ss-2*prod:
                    continue
                assert (plus-minus)%2 == 0
                q,t = (plus+minus)//2, (plus-minus)//2
                assert E*F-q*t == 1 and E*E+F*F+q*q+t*t == N
                yield E,q,t,F
                yield E,t,q,F


def subtractions(p):
    seen = set(initial(p))
    todo = list(seen)
    while todo:
        a,b,c,d = todo.pop()
        assert a*d-b*c == 1
        for nxt in ((a-c,b-d,c,d), (a,b,c-a,d-b), (a-b,b,c-d,d), (a,b-a,c,d-c)):
            if min(nxt) >= 0 and nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return sorted((E,F,t,q) for E,q,t,F in seen if t%12 == 11)


def certificate(p, item):
    E,F,t,q = item
    K, rem = divmod(p*(p+t), lcm(3*E,4*F))
    if rem:
        return None
    for A in divisors(K):
        for b in divisors(K//A):
            if (E*A+b)%t == 0:
                return A,b


if __name__ == '__main__':
    for p in (1201,2521,3361):
        data = subtractions(p)
        good = [(v, certificate(p,v)) for v in data if certificate(p,v)]
        print(p, len(data), good)
        if p == 2521:
            assert good == [((8,3,23,1),(2,53))]
        if p == 3361:
            assert len(data) == 137 and not good
            t, pair, _, sol = next(moves(p, 9))
            assert t == 107 and pair == (1,1) and sol == (867,27234,1556069058)
