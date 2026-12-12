"""Check the examples and limits of Link. Run with Python 3 and SymPy."""
from sympy import divisors, isprime


def opposite(n, t):
    residues = {d % t for d in divisors(n)}
    return any(-r % t in residues for r in residues)


def links(p, t):
    assert isprime(p) and p % 4 == 1 and t % 4 == 3 and 0 < t < p
    K = (p*t+1)//4
    for d in divisors(K):
        s = -p % (4*d)
        a = -(K//d) % t
        assert s*t == 4*d*a+1 and (p+s) % (4*d) == 0
        yield s, d, a


def miss(p, t):
    j = (t+1)//4
    assert not opposite((p*t+1)//4, t)
    assert not opposite(p*((p+t)//4), t)
    assert all((p+4*r) % t for r in divisors(j*j))


def check(p, s, t, T, k):
    pairs = []
    for i in (t, T):
        miss(p, i)
        row = [(d, a) for S, d, a in links(p, i) if S == s]
        assert all((a+z*b) % s for _, a in row for _, b in row for z in (1, p))
        pairs.append(row)
    for d, a in pairs[0]:
        for D, A in pairs[1]:
            if (a+k*A) % s == 0:
                x = (p+s)//4
                assert (k*d+D) % s == 0 and x % d == x % D == 0
                if k == 1:
                    r = d*(x//D)
                    h = (x+r)//s
                    assert x+r == h*s and h*h % r == (p+4*r) % (4*h-1) == 0
                print(p, s, (t, d, a), (T, D, A))
                return
    raise AssertionError("no linked pair")


if __name__ == "__main__":
    check(944329, 47, 603, 55, 944329)
    check(171292489, 35, 3, 215, 1)
    for t in (155, 179):
        edges = list(links(944329, t))
        print(t, len(edges), len({s for s, _, _ in edges}),
              [(s, d, a) for s, d, a in edges if a == 1])
    p = 2521
    for s, d, a in links(p, 3):
        x = (p+s)//4
        assert a == 2 and not opposite(p*x, s)
        print(p, d, s, x)
