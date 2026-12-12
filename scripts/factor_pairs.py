"""Stress test complementary factors jk=M. Run from the repository root."""
from argparse import ArgumentParser
from math import gcd

from probe import divisors_of_square, early, primes_below
from rank_probe import divisors


def offset(p, j):
    """Either completion row at M+j."""
    x = p//4+j
    q = 4*j-1
    return any((x+r) % q == 0 or (4*r+1) % q == 0 for r in divisors_of_square(x))


def joined(p, j):
    """Dual and both fixed tests at j, plus both linear branches for q=4j-1."""
    M = p//4
    assert M % j == 0
    k = M//j
    q = 4*j-1
    if offset(p, j) or any((p+4*d) % q == 0 for d in divisors_of_square(j)):
        return True
    # Any successful linear divisor is odd. The two forms are
    # p+q=4(M+j) and qp+1=4j(p-k). No coprimality of j and p-k is needed.
    def hit(s):
        return (s+1) % (4*q) == 0 or (s+p) % (4*q) == 0
    return (any(hit(s) for s in divisors(M+j)) or
            any(hit(e*t) for e in divisors(j) for t in divisors(p-k)))


def small_rescue(p):
    """Return the first Type II divisor on products dividing 6, if any."""
    assert p % 24 == 1
    for m in (1, 2, 3, 6):
        for u in sorted(divisors(m)):
            a = m//u
            if gcd(a, u) == 1:
                for s in sorted(divisors(a*p+u)):
                    if (s+1) % (4*m) == 0:
                        assert (p+s) % (4*m) == 0
                        return u, a, s
    return None


def regression():
    """The combined rule fails even with all products dividing M."""
    p = 16267729
    M = p//4
    assert not any(p % d == 0 for d in range(2, 4034)) and 4034**2 > p
    assert not early(p) and not offset(p, 4)
    assert all(not joined(p, j) for j in divisors(M))
    total = coprime = 0
    for m in divisors(M):
        for u in divisors(m):
            a = m//u
            total += 1
            coprime += gcd(a, u) == 1
            assert all((s+1) % (4*m) and (s+p) % (4*m) for s in divisors(a*p+u))
    assert (total, coprime) == (162, 135)
    assert (p+4) % 71 == 0 and 71 == 4*18-1  # dual at h=18, r=1
    assert (M+5)**2 % 58457 == 0 and (M+5+58457) % 19 == 0
    assert (8*p+1) % 303 == 0 and (303+p) % 32 == 0 and M % 8
    assert (p+8) % 543 == 0 and (543+1) % 32 == 0
    print("Regression at", p, "passed for all", total, "pairs with product dividing M")


def sample(bound):
    total = misses = unresolved = 0
    for p in primes_below(bound):
        if early(p) or offset(p, 4):
            continue
        total += 1
        if any(joined(p, j) for j in sorted(divisors(p//4))):
            continue
        misses += 1
        rescue = small_rescue(p)
        unresolved += rescue is None
        print(p, rescue)
    print("sample", total, "joined misses", misses, "also miss products dividing 6", unresolved)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, nargs="?", default=10**7)
    args = parser.parse_args()
    regression()
    sample(args.bound)
