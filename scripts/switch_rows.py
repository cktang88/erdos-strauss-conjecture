"""Local residue check for research/Switch.md. No primality conjecture used."""
from math import isqrt


def divisors(n):
    return {a for d in range(1, isqrt(n)+1) if n % d == 0 for a in (d, n//d)}


def strip(n, q):
    while n % q == 0:
        n //= q
    return n


def test(q=17, c=5, bound=4*17**2):
    # p = c modulo q^4, p = 1 at all other small prime powers.
    assert divisors(q) == {1, q} and q > 7
    assert pow(c, q//2, q) == q-1
    assert max(c*bound+1, c+bound) < q**4 and 0 < c
    checked = 0
    for t in range(3, bound+1, 4):
        u = strip(t, q)
        p = 1 + u*((c-1)*pow(u, -1, t//u) % (t//u))
        h0 = strip((t+1)//4, q)
        for row, num, residue in (("X", c+t, p), ("K", c*t+1, 1)):
            D = h0*(num//strip(num, q))
            cofactor = residue*pow(4*D, -1, t) % t
            S = {a*b*d % t for a in divisors(D) for b in (1, cofactor)
                 for d in ((1, p) if row == "X" else (1,))}
            assert all((-s) % t not in S for s in S), (row, t)
            checked += 1
    return checked


if __name__ == "__main__":
    print(f"{test()} row checks passed")
