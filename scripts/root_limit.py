"""Exhaust the single-modulus two-root test for all m dividing 165.

RootLimit.finite supplies a short e and a divisibility test on h^2.
There is no numerical cutoff on the prime factor ell. Requires SymPy.
"""
from math import gcd, prod

from sympy import divisors, factorint, isprime

from probe import divisors_of_square


def possible():
    # A single factorization of e^2+44 serves all the eligible cofactors.
    limits = {m: 22*(m+1)**2 for m in divisors(165)}
    todo = set()
    for e in range(4, max(limits.values()) + 1, 4):
        f = factorint(e*e + 44)
        assert prod(l**k for l, k in f.items()) == e*e + 44
        assert all(isprime(l) for l in f)
        for l in f:
            if l <= 11:
                continue
            for m, limit in limits.items():
                if e > limit or (m*l+1) % 4:
                    continue
                h = (m*l+1)//4
                if h*h % (e//4) == 0 or (e % 176 == 0 and h*h % (e//176) == 0):
                    todo.add((m, l))
    return sorted(todo)


def both_roots(m, l, p11):
    h = (m*l+1)//4
    matches = {(-4*r % l, r) for r in divisors_of_square(h)
               if (16*r*r+44) % l == (4*r+1) % gcd(m, 15) == 0
               and (m % 11 or (4*r+p11) % 11 == 0)}
    if len({root for root, _ in matches}) == 2:
        return m, l, p11, h, sorted(matches)


def main():
    todo = possible()
    print("Candidates", len(todo), "largest prime", max(l for _, l in todo))
    for m, l in todo:
        for p11 in (2, 6):
            answer = both_roots(m, l, p11)
            if answer:
                print(answer)


if __name__ == "__main__":
    main()
