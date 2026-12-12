"""Proper splits of the cofactor at two different indices. Standard library only."""
from array import array
from math import gcd, isqrt

from factor_pairs import offset
from probe import early, primes_below
from rank_probe import divisors


def splits(p):
    """Direct exhaustive check at one prime. u is the least positive source."""
    for U in range(4, (p+2)//7 + 1):
        for D in divisors(p+U):
            if D == p+U or D % 4 != 3:
                continue
            I = (D+p) % (4*U) == 0
            II = (D+1) % (4*U) == 0
            if not (I or II):
                continue
            for q in divisors(D):
                if not 1 < q < min(D, U):
                    continue
                u = U % q
                assert u and (p+u) % q == 0
                yield U, D, q, u, I, II


def scan(bound):
    """Generate hits by the two product identities instead of factoring p+U."""
    n = bound-1
    primes = list(primes_below(bound))
    left = set(primes)
    restricted = set(primes)
    # Least prime factor of each odd composite. A prime retains the value zero.
    spf = array('I', [0])*bound
    for q in range(3, isqrt(n)+1, 2):
        if not spf[q]:
            for d in range(q*q, bound, 2*q):
                if not spf[d]:
                    spf[d] = q

    def strike(D, U, start, step):
        m = gcd(D, U+1)
        shared = m > 1 and (m < U or spf[m])
        for p in range(start, bound, step):
            left.discard(p)
            if shared:
                restricted.discard(p)

    # I: p = (3+4j)DU - U - D. Both U >= 4 and D >= 15.
    for D in range(15, (n+4)//11 + 1, 4):
        if spf[D]:
            for U in range(spf[D]+1, (n+D)//(3*D-1)+1):
                strike(D, U, (3*D-1)*U-D, 4*D*U)
    # II: D = 4kU-1 and p = Dh-U for h >= 2.
    for k in range(1, (n+6)//32 + 1):
        for U in range(4, (n+2)//(8*k-1)+1):
            D = 4*k*U-1
            if 0 < spf[D] < U:
                strike(D, U, 2*D-U, D)
    survivors = {p for p in primes if not early(p) and not offset(p, 4)}
    print("six classes", len(primes), "misses", sorted(left))
    print("four offsets", len(survivors), "misses", sorted(left & survivors),
          "misses restricting q to divisors of M", sorted(restricted & survivors))


def checks():
    for p in (3529, 5569, 92401, 14401, 131041, 163249, 241921):
        rows = sorted(splits(p))
        print(p, "counts I, II", sum(r[4] for r in rows), sum(r[5] for r in rows),
              "first", rows[:1])
        if p in (3529, 5569, 92401):
            assert not rows
        if p == 14401:
            assert rows and all((p//4) % row[2] for row in rows)
        if p == 163249:
            assert not early(p) and not offset(p, 4)
            for U in (2, 59, 236):
                D = list(divisors(p+U))
                print(U, [d for d in D if (d+p) % (4*U) == 0],
                      [d for d in D if (d+1) % (4*U) == 0])


if __name__ == "__main__":
    checks()
    scan(10**7)
