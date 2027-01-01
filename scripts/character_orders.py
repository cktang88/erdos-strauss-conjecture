"""Replay finite examples for B4 in programs/B.md. Requires SymPy.

The character test uses the cyclic group modulo a prime q. If q-1 = t*m
and the least prime factor of m exceeds t, the characters of order below
that least factor are exactly the t characters with order dividing t.
They all take value 1 at c precisely when c**m = 1 modulo q.
"""

from math import isqrt
from sympy import divisors, factorint, isprime, primerange

from numerator_controls import residues_of_divisors_of_square


# n, q, h, m, target. The hard-prime rows are in the proof's band for P=n.
HARD = [
    (8803369, 1787, 19, 47, 295),
    (1001547692209, 284759, 173, 823, 170663),
    (100001296903369, 6496307, 967, 3359, 3542118),
]
EXTRA = [
    (8803369, 43, 3, 7, 16),  # Before the first successful index 27
    (1044241, 683, 11, 31, 358),
    (6207601, 607, 3, 101, 47),
    (2521, 43, 3, 7, 4),
    (83449, 67, 3, 11, 25),
    (2763601, 1091, 5, 109, 521),
]


def check_row(n, q, h, m, c):
    t = 2*h
    i = (q+1)//4
    x = n//4+i
    assert n % 4 == 1 and isprime(q) and isprime(h) and 4*i == q+1
    assert 3*i*i <= n//4 and q-1 == t*m
    least = min(factorint(m))
    assert t < least
    assert [d for d in divisors(q-1) if d < least] == divisors(t)
    assert c == (-x) % q == (-n*pow(4, -1, q)) % q
    assert pow(c, m, q) == 1
    for v in i, x:
        residues = residues_of_divisors_of_square(factorint(v), q)
        assert 1 in residues and c not in residues
    print(f"n={n} i={i} q={q} target={c} characters={t} order<{least} both miss")


def main():
    for n, q, h, m, c in HARD:
        assert isprime(n) and n < 16*q*q < 9*n
        check_row(n, q, h, m, c)
    for row in EXTRA:
        check_row(*row)
    # The target of a square input is a nonsquare when q = 3 mod 4
    # and q does not divide n. Then even the character of order 2 fails at 1.
    n = 2521**2
    for q in primerange(3, 4*isqrt((n-1)//12)):
        if q % 4 == 3 and n % q:
            c = (-n*pow(4, -1, q)) % q
            assert pow(c, (q-1)//2, q) == q-1
    print("Square control and all rows passed.")


if __name__ == "__main__":
    main()
