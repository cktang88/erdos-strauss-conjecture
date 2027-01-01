"""Exact controls for Program C's odd packet. No floating point or tolerance."""
from math import prod, gcd
from pathlib import Path
from runpy import run_path
from sympy import divisors, factorint, isprime, primitive_root, primerange

# Reuse the proved outward rounding scheme. Works under Python's -I flag.
angles = run_path(str(Path(__file__).with_name("norm_target.py")))
SCALE, magnitude = angles["SCALE"], angles["magnitude"]


def certify(n, lo, hi, unit, probe, limit):
    """Use only the aggregate magnitude intervals, except for the sampled signs.
    Representatives h and -h count together. Return a lower bound on the margin,
    in units of 1/unit, and a lower bound on old samples required for this list.
    """
    half = n//2
    reps = range(1, half+1)
    def fold(i):
        return min(i % n, -i % n)

    def mult(i):
        return 1 if i == half else 2

    def margin():
        return sum(mult(h)*(lo[h] if known.get(h) == 1 else -hi[h])
                   for h in reps if h % 2)

    # Individual-tail method needs 2 + 2*sum of retained magnitudes > total.
    need = sum(mult(h)*lo[h] for h in reps)-unit
    old_lower = 0
    for value in sorted((mult(h)*hi[h] for h in reps), reverse=True):
        if need < 0:
            break
        old_lower += 1
        need -= 2*value

    known = {0: 1}
    samples = []
    threshold = unit**3
    squares = [x*x*unit for x in lo]
    for h in sorted((i for i in reps if i % 2), key=lambda i: (-hi[i], i)):
        if h in known or lo[h] == 0:
            continue
        if len(samples) == limit:
            break
        samples.append(h)
        known[h] = probe(h)
        queue = [h]
        for i in queue:
            for j in list(known):
                for t in (fold(i+j), fold(i-j)):
                    if t in known or lo[t] == 0:
                        continue
                    if squares[i]+squares[j]+squares[t]+2*lo[i]*lo[j]*lo[t] > threshold:
                        known[t] = known[i]*known[j]
                        queue.append(t)
        if margin() > 0:
            break
    return margin(), samples, known, old_lower


def test(p, q, j=1, report=False):
    assert p % 4 == 1 and isprime(q) and q % 4 == 3 and pow(p, (q-1)//2, q) == q-1
    N, n = p*p+4*q, q-1
    g0 = int(primitive_root(q))**2 % q
    g = next(t for t in range(g0, 4*q, q) if t % 4 == 3)
    index = {pow(g, h, 4*q): h for h in range(n)}
    assert len(index) == n
    b = index[-p % (4*q)]
    labels = [index[int(r) % (4*q)] for r, e in factorint(N).items() for _ in range(e)]
    phase, remainder = divmod(sum(labels)-2*b, n)
    assert not remainder
    unit = SCALE**len(labels)
    lo, hi = [], []
    for h in range(n//2+1):
        intervals = [magnitude(min(h*a % n, -h*a % n), n) for a in labels]
        lo.append(prod(v[0] for v in intervals))
        hi.append(prod(v[1] for v in intervals))

    def probe(h):
        # A zero cosine does not have a sign.
        assert lo[h] > 0
        return (-1)**((h*phase+sum((2*h*a+n)//(2*n) for a in labels)) % 2)

    margin, samples, known, old = certify(n, lo, hi, unit, probe, 16)
    # Only here verify against actual signs and enumerate the subproducts.
    assert all(probe(h) == s for h, s in known.items())
    residues = [0]
    for a in labels:
        residues.extend([(x+a) % n for x in residues])
    c0 = residues.count(b)
    opposite = residues.count((b+n//2) % n)
    assert 2*len(residues)*margin <= n*unit*(c0-opposite)
    ds = [s for s in divisors(N) if (p+s) % (4*q) == 0]
    assert bool(ds) == bool(c0)
    for s in ds:
        a, v = (p+s)//(4*q), (p+N//s)//(4*q)
        x, y, z = q*a, q*v, p*q*a*v
        assert 4*x*y*z == p*(x*y+y*z+x*z) and gcd(x, y, z) == q
        assert j == 1 or gcd(x, y, z) % j
    if report:
        assert c0 > opposite and margin > 0 and len(samples) < old
        print(p, q, "sampled", len(samples), "old needs at least", old,
              "C0, C_half", c0, opposite, "s", ds[0])
    return margin > 0


if __name__ == "__main__":
    angles["verify_pi_bounds"]()
    hard = (8803369, 1001547692209, 100001296903369)
    for p, q in ((hard[0], 311), (hard[1], 67), (hard[2], 3191), (hard[2], 6271)):
        assert isprime(p)
        test(p, q, report=True)
    composite = (1044241, 6207601, 2521**2)
    numerators = ((241, 2), (1129, 3), (2521, 3), (12241, 3), (83449, 4), (2763601, 5))
    for p, j in [(p, 1) for p in hard+composite]+list(numerators):
        successes = [q for q in primerange(3, 200) if q % 4 == 3
                     and pow(p, (q-1)//2, q) == q-1 and test(p, q, j)]
        print(p, "multiplier", j, "odd-packet offsets below 200", successes)
