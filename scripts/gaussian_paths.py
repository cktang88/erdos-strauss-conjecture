"""Compare Gaussian paths, a size-matched interval and the longest initial segment."""
from math import gcd, isqrt, lcm
from probe import early, primes_below

def reps(n):
    for i in range(isqrt(n) + 1):
        j = isqrt(n - i*i)
        if i*i + j*j == n and gcd(i, j) == 1:
            yield i, j

def coordinates(p):
    out = set()
    for e in [1, 2, 4]:
        f = 1 if e == 1 else 2
        shifted = list(reps((e*e*p + 4)//(f*f)))
        if not shifted:
            return set()
        for a, b in reps(p):
            for h, i in shifted:
                C, D = f*h, f*i
                if (C + e*a)%2:
                    continue
                for x in [a, -a]:
                    for y in [b, -b]:
                        u,v,w,z = (abs(t)//2 for t in [C+e*x, D+e*y, e*y-D, C-e*x])
                        assert abs(u*z-v*w) == 1 and u*u+v*v+w*w+z*z == e*e*p+2
                        for l,r in [(u,v), (w,z), (u,w), (v,z)]:
                            while l and r:
                                out.update((l,r))
                                if l < r:
                                    l,r = r,l
                                l -= r
    return out

def pair(p, values):
    ds = [d for d in sorted(values) if pow(d,(p-1)//2,p) == p-1]
    for a in sorted(values):
        for d in ds:
            h = 4*a*d
            if h >= 2*p:
                break
            r = (-p)%h
            t = pow(r,-1,h)
            c = (r*t-1)//h
            if a >= c and ((a-c)%r == 0 or (a-c)%t == 0):
                s = r if (a-c)%r == 0 else r+h*((a-c)//t)
                u = (s+p)//h
                v, rem = divmod(p*a+u,s)
                assert not rem and v > 0
                x,y,z = u*a*d, u*v*d, p*a*v*d
                assert 4*x*y*z == p*(x*y+x*z+y*z)
                return a,d,s,x,y,z

def single(p,g):
    if 2*g >= p:
        return False
    r = (-p)%(4*g)
    t = pow(r,-1,4*g)
    c = (r*t-1)//(4*g)
    return g%c == 0 or any(g%a == 0 and ((a-c)%r == 0 or (a-c)%t == 0)
                           for a in range(c+1,g//11+1))

def frames(p):
    for e in (1, 2, 4):
        norm = e*e*p+2
        bound = isqrt(norm)
        for t in range(11, bound+1, 12):
            for E in range(1, bound+1):
                for F in range(1, bound+1):
                    q, rem = divmod(E*F-1, t)
                    if not rem and E*E+F*F+t*t+q*q == norm:
                        yield E, F, t, q


if __name__ == '__main__':
    assert not list(frames(1201))
    matrices = list(frames(2521))
    assert matrices == [(1,36,35,1), (36,1,35,1), (14,84,47,25), (84,14,47,25)]
    assert all(2521*(2521+t) % lcm(3*E,4*F) for E,F,t,q in matrices)
    out = coordinates(2521)
    assert len(out) == 103 and not any(single(2521,g) for g in out)
    print('2521', pair(2521,out), flush=True)
    count = [0,0]
    matched = prefix = 0
    for p in primes_below(20_000_000):
        if p <= 1000 or (p >= 1_000_000 and early(p)):
            continue
        out = coordinates(p)
        if out:
            count[int(p >= 1_000_000)] += 1
            assert pair(p,out), p
            matched += pair(p, set(range(1,len(out)+1))) is not None
            r = 0
            while r+1 in out:
                r += 1
            prefix += pair(p, set(range(1,r+1))) is not None
    print("samples", count, "matched interval", matched, "initial segment", prefix)
    assert count == [474,916] and matched == 1390 and prefix == 1326
