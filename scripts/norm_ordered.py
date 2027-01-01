"""Finite controls for the ordered lists and exact aggregate comparison in C3.
The small-input prefix tests do not assert any asymptotic threshold.
"""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import gcd, prod
from pathlib import Path
from runpy import run_path

from sympy import factorint, primerange, primitive_root

packet = run_path(str(Path(__file__).with_name("norm_packets.py")))
scale, magnitude = packet["SCALE"], packet["magnitude"]


def check_ambiguity():
    # Equal circular autocorrelation is exactly equal squared Fourier magnitude.
    # The square of the total mass is removed by reducing the integer vector.
    for n, kmax in [(6, 5), (10, 4), (18, 4), (30, 3)]:
        seen = defaultdict(set)
        for k in range(1, kmax+1):
            for labels in combinations_with_replacement(range(n), k):
                if sum(labels) % 2:
                    continue
                b = sum(labels)//2 % n
                bins = [0]*n
                bins[-b % n] = 1
                for j in labels:
                    bins = [x+bins[(i-j) % n] for i, x in enumerate(bins)]
                auto = [sum(x*bins[(i-t) % n] for i, x in enumerate(bins)) for t in range(n)]
                rotated = bins[n//2:]+bins[:n//2]
                seen[tuple(a//gcd(*auto) for a in auto)].add(
                    tuple(c//gcd(*bins) for c in min(bins, rotated)))
        assert all(len(group) == 1 for group in seen.values())
        print("order", n, "autocorrelations checked", len(seen))


def run_row(p, q, multiplier):
    N, n = p*p+4*q, q-1
    g0 = int(primitive_root(q))**2 % q
    g = next(t for t in range(g0, 4*q, q) if t % 4 == 3)
    index = {pow(g, h, 4*q): h for h in range(n)}
    assert len(index) == n
    b = index[-p % (4*q)]
    selected = sorted(map(int, factorint(N)))
    positive = packets = 0

    def interval(a, h):
        return magnitude(min(h*a % n, -h*a % n), n)

    def sign(a, h):
        return (-1)**((2*h*a+n)//(2*n))

    # Small-prime surrogate for the medium interval. Test each numerical prefix.
    for k in range(1, len(selected)+1):
        primes = selected[:k]
        labels = [index[r % (4*q)] for r in primes]
        left = N//prod(primes)
        complete = labels+[index[left % (4*q)]]
        phase, rem = divmod(sum(complete)-2*b, n)
        assert rem == 0
        unit = scale**(k+1)
        head = unit
        lo, hi = [], []
        # Use the same denominator for the k factors plus the phase and
        # for the complete k+1 blocks. Enforce the sign only off a zero.
        for h in range(n):
            ranges = [interval(a, h) for a in labels]
            low, high = prod(x for x, _ in ranges), prod(y for _, y in ranges)
            if h and 4*n*high >= scale**k:
                delta = sum(labels)-2*b
                dmin, dmax = interval(delta, h)
                signed = sign(delta, h)*prod(sign(a, h) for a in labels)
                head += low*dmin if signed > 0 else -high*dmax
            if h <= n//2:
                lmin, lmax = interval(complete[-1], h)
                lo.append(low*lmin)
                hi.append(high*lmax)

        def probe(h):
            return (-1)**(phase*h)*prod(sign(a, h) for a in complete)

        margin, _, _, _ = packet["certify"](n, lo, hi, unit, probe, 16)
        subs = [1]
        for r in primes:
            subs += [d*r for d in subs]
        hits = [s for s in subs if (p+s) % (4*q) == 0]
        other = sum(index[d % (4*q)] == (b+n//2) % n for d in subs)
        assert 2*len(subs)*margin <= n*unit*(len(hits)-other)
        if 2*head >= unit:
            assert 4*n*len(hits) >= 2**k
            positive += 1
        if margin > 0:
            assert len(hits) > other
            packets += 1
        for s in hits:
            a, v = (s+p)//(4*q), (N//s+p)//(4*q)
            x, y, z = q*a, q*v, p*q*a*v
            assert gcd(x, y, z) == q and 4*x*y*z == p*(x*y+x*z+y*z)
            assert multiplier == 1 or q % multiplier
    return positive, packets


if __name__ == "__main__":
    packet["angles"]["verify_pi_bounds"]()
    check_ambiguity()
    controls = [(u, 1) for u in (8803369, 1001547692209, 100001296903369,
                                 1044241, 6207601, 2521**2)]
    controls += [(241, 2), (1129, 3), (2521, 3), (12241, 3), (83449, 4), (2763601, 5)]
    for p, j in controls:
        results = {q: run_row(p, q, j) for q in primerange(3, 200)
                   if q % 4 == 3 and pow(p, (q-1)//2, q) == q-1}
        print(p, "offsets with positive retained sum", [q for q, (a, _) in results.items() if a],
              "odd packet", [q for q, (_, c) in results.items() if c])
