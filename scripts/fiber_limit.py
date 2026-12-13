"""Exhaust all reciprocal hits for 14401, then test every nontrivial CRT bound."""
from math import isqrt

from encounter import factors
from fiber import divisors, fiber, splits
from probe import divisors_of_square


def triples(p):
    # x < p and p prime, so divisor exponents for p and x are independent.
    for x in range(p//4+1, 3*p//4+1):
        s, B = 4*x-p, p*x
        for e in divisors_of_square(x):
            for d in (e, e*p, e*p*p):
                if d > B:
                    continue
                y, r = divmod(B+d, s)
                z, w = divmod(B+B*B//d, s)
                if r == w == 0 and x <= y <= z:
                    assert 4*x*y*z == p*(x*y+x*z+y*z)
                    yield x, y, z


def check():
    p = 14401
    assert all(p % i for i in range(2, isqrt(p)+1))
    sols = set(triples(p))
    T = {(4*(x//p)-1)//p for sol in sols for x in sol
         if x % p == 0 and (4*(x//p)-1) % p == 0}
    print("Triples", len(sols), "candidate offsets", sorted(T))
    assert len(sols) == 26
    assert T == {11, 39, 191, 527, 759, 1223, 1407, 3327, 12911, 38175}
    for t in sorted(T):
        K = (p*t+1)//4
        assert p*t+1 == 4*K
        f = factors(K, range(2, isqrt(K)+1))
        S = {d % t for d in divisors(f)}
        assert any(-x % t in S for x in S)
        assert not any(fiber(S, a, b) for a, b in [(1, t)] + splits(t))
    print("No strict capacity certificate with b > 1.")


if __name__ == '__main__':
    check()
