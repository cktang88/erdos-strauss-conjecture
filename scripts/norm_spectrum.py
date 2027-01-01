"""Exact finite controls for the signed norm correlation. Requires SymPy."""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from sympy import divisors, factorint, isprime, primerange, primitive_root


def labels(q):
    g = next(x for x in range(int(primitive_root(q))**2 % q, 4*q, q) if x % 4 == 3)
    index = {pow(g, j, 4*q): j for j in range(q-1)}
    assert len(index) == q-1
    return index


def old_bound(q, args):
    n = q-1
    return sum(prod(Fraction(n*n-4*min(h*a % n, -h*a % n)**2, n*n)
                    for a in args) for h in range(1, n))


def signed(n, left, reserve, omit_three=False):
    # Integer subproduct convolution replays the same Fourier polynomial exactly.
    counts = [1]+[0]*(n-1)
    for a in left:
        counts = [c+counts[(j-a) % n] for j, c in enumerate(counts)]
    f = [Fraction(n*c, 2**len(left))-1 for c in counts]
    eta = 0
    if omit_three:
        # Averaging over a residue class mod 3 retains just order 1 and 3.
        assert n % 3 == 0
        u = [sum(f[j::3])/(n//3) for j in range(3)]
        eta = Fraction(2, 2**sum(a % 3 != 0 for a in left))
        assert max(map(abs, u)) <= eta
        f = [x-u[j % 3] for j, x in enumerate(f)]
    C = sum(prod(f[(j-b) % n]**2 for b in reserve) for j in range(n))
    passed = eta < 1 and C < (1-eta)**(2*len(reserve))
    covered = all(any(counts[(j-b) % n] for b in reserve) for j in range(n))
    assert not passed or covered
    return passed, C, eta


def triple(p, q, s):
    N = p*p+4*q
    assert N % s == 0 and (p+s) % (4*q) == (p+N//s) % (4*q) == 0
    a, v = (p+s)//(4*q), (p+N//s)//(4*q)
    assert 4*q*a*v == p*(a+v)+1
    x, y, z = q*a, q*v, p*q*a*v
    assert gcd(x, y, z) == q and 4*x*y*z == p*(x*y+y*z+x*z)
    return x, y, z


def separation():
    p, q = 46235281, 31
    assert isprime(p) and isprime(q) and pow(p, (q-1)//2, q) == q-1 and p % 840 == 1
    N = p*p+4*q
    A, B = [5, 19, 41, 173, 43321], [1, 67, 1093]
    assert all(isprime(f) for f in A+B[1:]) and N == prod(A)*prod(B)
    log = labels(q)
    l, r = [[log[f % (4*q)] for f in fs] for fs in (A, B)]
    R = old_bound(q, l+r[1:])
    assert R == Fraction(1105714591742, 1037970703125) > 1
    ok, C, eta = signed(q-1, l, r, True)
    assert ok and eta == Fraction(1, 16) and C == Fraction(12994425, 536870912)
    assert all(signed(q-1, l, [t])[0] is False for t in r)
    targets = [s for s in divisors(N) if (s+p) % (4*q) == 0]
    assert targets == [134767, 15862200755]
    assert all(len(factorint(s)) >= 3 for s in targets)
    x, i = (p+q)//4, (q+1)//4
    assert all((x+d) % q and (4*d+1) % q for d in divisors(x*x))
    assert all((p+4*d) % q for d in divisors(i*i))
    print("Row misses and old R =", R, "signed C =", C, "eta =", eta,
          "triple =", triple(p, q, targets[0]))


def controls():
    hard = (8803369, 1001547692209, 100001296903369)
    composite = (1044241, 6207601, 2521**2)
    numerators = ((241, 2), (1129, 3), (2521, 3), (12241, 3), (83449, 4), (2763601, 5))
    for p, j in [(p, 1) for p in hard+composite]+list(numerators):
        hits, full, guaranteed = [], [], []
        for q in primerange(3, 200):
            if q % 4 != 3 or pow(p, (q-1)//2, q) != q-1:
                continue
            N = p*p+4*q
            log = labels(q)
            d = divisors(N)
            targets = [s for s in d if (p+s) % (4*q) == 0]
            for s in targets:
                x, y, z = triple(p, q, s)
                assert j == 1 or gcd(x, y, z) % j
            if targets:
                hits.append(q)
            if len({s % (4*q) for s in d}) != q-1:
                continue
            full.append(q)
            # If even all divisors fail to cover G, (1) is impossible for any split.
            factors = [log[f % (4*q)] for f in factorint(N)]
            ok = False
            for size in range(1, len(factors)):
                for selected in combinations(range(len(factors)), size):
                    a = [e for i, e in enumerate(factors) if i not in selected]
                    b = [e for i, e in enumerate(factors) if i in selected]
                    for reserve in [b, [0]+b]:
                        ok |= signed(q-1, a, reserve)[0]
            if ok:
                guaranteed.append(q)
                assert targets
        if p in hard:
            assert not full
        print(p, "norm hits", hits, "full coverage", full, "full-frequency test", guaranteed)


if __name__ == "__main__":
    separation()
    controls()
