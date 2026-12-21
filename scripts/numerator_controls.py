"""Program B: numerator controls (Schinzel's family m/n).

For a prime p and j >= 1, 4j/p = 1/x + 1/y + 1/z in positive integers exactly when 4/p has a solution with all
three denominators divisible by j. So the numerators m = 4j are sub-problems of the Erdos-Straus equation at the
same prime, and unlike it they have prime inputs with no solution. This script

1. decides m/n exactly by complete search (x ranges over n/m < x <= 3n/m and m/n - 1/x = a/b is a sum of two
   unit fractions exactly when b^2 has a divisor congruent to -b modulo a), and reproduces the recorded lists
   of primes without a solution;
2. for selected pairs without a solution, exhibits a point in the Brauer-Manin set of positive integral adelic
   points of m*u1*u2*u3 = n*(u1*u2 + u1*u3 + u2*u3): a positive real point, a signed integer solution with nonzero
   coordinates at the primes other than n, and at n a local integral point chosen so that the invariants of the
   quaternion algebra (-u1/u3, -u2/u3) of Bright and Loughran sum to zero.

Finite computation only. Requires SymPy. `--big` also re-checks the three largest controls quoted in programs/B.md.
The long ranges in that table come from scripts/numerator_fails.c.
"""
from argparse import ArgumentParser
from fractions import Fraction as Fr
from math import gcd

from sympy import factorint, isprime, primerange

# Primes n < 3000 (n not dividing m) for which m/n is not a sum of three unit fractions.
RECORDED = {
    4: [],
    5: [],
    6: [],
    7: [],
    8: [3, 11, 17, 131, 241],
    12: [5, 7, 13, 29, 31, 37, 73, 97, 193, 433, 577, 1129, 1657, 1873, 2521, 2593],
    16: [7, 11, 13, 17, 23, 37, 73, 97, 113, 131, 167, 193, 241, 257, 421, 577, 593, 641, 769, 1201, 1489, 2113,
         2521, 2689],
    20: [7, 11, 23, 29, 41, 43, 47, 61, 67, 83, 89, 103, 107, 127, 149, 163, 167, 181, 223, 241, 347, 383, 401,
         421, 503, 601, 641, 761, 809, 887, 907, 1049, 1201, 1451, 1607, 1801, 2161, 2341, 2521, 2687, 2801],
}
WITNESSES = [(8, 11), (8, 17), (8, 241), (12, 73), (12, 1129), (12, 2521), (16, 2521), (20, 2521)]
BIG = [(12, 12241), (16, 83449), (20, 2763601)]


def residues_of_divisors_of_square(factors, a):
    """Residues modulo a of all divisors of b^2, where b has the given factorization."""
    out = {1 % a}
    for q, e in factors.items():
        powers = [pow(q, k, a) for k in range(2*e+1)]
        out = {d*w % a for d in out for w in powers}
    return out


def solution(m, n):
    """A triple x <= y <= z of positive integers with m/n = 1/x + 1/y + 1/z, or None. Complete search."""
    fn = factorint(n)
    for x in range(n//m+1, 3*n//m+1):
        a, b = m*x-n, n*x
        if a <= 0:
            continue
        g = gcd(a, b)
        a, b = a//g, b//g
        f = dict(fn)
        for q, e in factorint(x).items():
            f[q] = f.get(q, 0)+e
        for q, e in factorint(g).items():
            f[q] -= e
        f = {q: e for q, e in f.items() if e}
        if (-b) % a not in residues_of_divisors_of_square(f, a):
            continue
        divisors = [1]
        for q, e in f.items():
            divisors = [d*q**k for d in divisors for k in range(2*e+1)]
        for d in divisors:
            if (d+b) % a == 0:
                y, z = (d+b)//a, (b*b//d+b)//a
                assert Fr(1, x)+Fr(1, y)+Fr(1, z) == Fr(m, n)
                return tuple(sorted((x, y, z)))
    return None


def valuation(x, p):
    x = Fr(x)
    num, den, k = x.numerator, x.denominator, 0
    while num % p == 0:
        num //= p
        k += 1
    while den % p == 0:
        den //= p
        k -= 1
    return k


def unit_part(x, p, modulus):
    x = Fr(x)/Fr(p)**valuation(x, p)
    return x.numerator*pow(x.denominator, -1, modulus) % modulus


def hilbert(a, b, p):
    """Hilbert symbol (a, b)_p for nonzero rationals; p = 0 is the real place."""
    a, b = Fr(a), Fr(b)
    if p == 0:
        return -1 if a < 0 and b < 0 else 1
    al, be = valuation(a, p), valuation(b, p)
    if p == 2:
        u, v = unit_part(a, 2, 8), unit_part(b, 2, 8)
        e = (u-1)//2*((v-1)//2)+al*((v*v-1)//8)+be*((u*u-1)//8)
        return -1 if e % 2 else 1
    u, v = unit_part(a, p, p), unit_part(b, p, p)
    def legendre(t):
        return 1 if pow(t, (p-1)//2, p) == 1 else -1
    s = -1 if al*be*((p-1)//2) % 2 else 1
    if be % 2:
        s *= legendre(u)
    if al % 2:
        s *= legendre(v)
    return s


def algebra(u, p):
    """Local invariant, as a sign, of the quaternion algebra (-u1/u3, -u2/u3) at a point with nonzero coordinates."""
    return hilbert(-Fr(u[0])/u[2], -Fr(u[1])/u[2], p)


def on_surface(u, m, n):
    return m*u[0]*u[1]*u[2] == n*(u[0]*u[1]+u[0]*u[2]+u[1]*u[2])


def signed_solution(m, n, bound=4000):
    """An integer solution with nonzero coordinates that are not all positive."""
    for x in range(1, bound):
        r = Fr(m, n)-Fr(1, x)
        if r == 0:
            continue
        a, b = r.numerator, r.denominator
        divisors = [1]
        for q, e in factorint(abs(b)).items():
            divisors = [d*q**k for d in divisors for k in range(2*e+1)]
        for d0 in divisors:
            for d in (d0, -d0):
                if d != -b and (d+b) % a == 0 and (b*b//d+b) % a == 0:
                    u = (x, (d+b)//a, (b*b//d+b)//a)
                    if 0 not in u and min(u) < 0:
                        assert on_surface(u, m, n)
                        return u
    raise ValueError((m, n))


def local_point(m, n, a):
    """The point (a, u2, -1) of the surface. For n prime not dividing m*a it is integral at n and v_n(u2) = 1."""
    u1, u3 = Fr(a), Fr(-1)
    u = (u1, n*u1*u3/(m*u1*u3-n*(u1+u3)), u3)
    assert on_surface(u, m, n) and all(valuation(c, n) >= 0 for c in u) and valuation(u[1], n) == 1
    return u


def witness(m, n):
    """An adelic point in the Brauer-Manin set although m/n has no solution. Returns its components."""
    assert isprime(n) and n % 2 and m % n and solution(m, n) is None
    global_point = signed_solution(m, n)
    places = set(factorint(2*m*n))
    for c in global_point:
        places |= set(factorint(abs(c)))
    signs = {p: algebra(global_point, p) for p in places}
    real = algebra(global_point, 0)
    product = real
    for s in signs.values():
        product *= s
    # At an odd prime where both entries are units the symbol is 1, so this is the full product formula.
    assert product == 1
    nonresidue = next(a for a in range(2, n) if pow(a, (n-1)//2, n) == n-1)
    minus, plus = local_point(m, n, nonresidue), local_point(m, n, 1)
    assert algebra(minus, n) == -1 and algebra(plus, n) == 1
    away = 1
    for p, s in signs.items():
        if p != n:
            away *= s
    needed = -away            # a positive real point contributes -1
    at_n = minus if needed == -1 else plus
    assert -1*away*algebra(at_n, n) == 1
    return global_point, at_n, needed


def main():
    parser = ArgumentParser()
    parser.add_argument('--bound', type=int, default=3000)
    parser.add_argument('--big', action='store_true')
    args = parser.parse_args()
    for m, recorded in RECORDED.items():
        found = [n for n in primerange(3, args.bound) if m % n and 3*n >= m and solution(m, n) is None]
        assert found == [n for n in recorded if n < args.bound], (m, found)
        print(f'numerator {m}: primes below {args.bound} with no solution: {found}')
    for m, n in WITNESSES+(BIG if args.big else []):
        point, at_n, sign = witness(m, n)
        print(f'{m}/{n}: no solution; Brauer-Manin point from {point} away from {n} and '
              f'({at_n[0]}, {at_n[1]}, {at_n[2]}) at {n} with invariant {sign}')
    print('numerator controls: ok')


if __name__ == '__main__':
    main()
