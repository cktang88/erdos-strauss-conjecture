"""Test the cardinality conditions of ESC.Sparse for one prime, using exact integers."""
from argparse import ArgumentParser
from math import isqrt


def divisors(x):
    values = [1]
    d = 2
    while d*d <= x:
        if x % d == 0:
            n = len(values)
            while x % d == 0:
                x //= d
                values.extend([d*v for v in values[-n:]])
        d = 3 if d == 2 else d+2
    if x != 1:
        values += [x*v for v in values]
    return values


def growth_failure(p, t, a, u):
    """Return an exponent j with p^j = -1 and j*a > (j-1)*u, or zero."""
    r = 1
    for j in range(1, t+1):
        if j*(u-a) >= u:
            break
        r = (r*p) % t
        if r == t-1:
            return j
        if r == 1:
            break
    return 0


def report(p):
    if p <= 2 or p % 4 != 1 or any(p % q == 0 for q in range(2, isqrt(p)+1)):
        raise ValueError("Give a prime congruent to one modulo four")
    hits = []
    dense = []
    rotation = []
    for t in range(3, p, 4):
        x = (p+t)//4
        a = {d % t for d in divisors(x)}
        u = a | {(d*p) % t for d in a}
        # On failure both inequalities already follow from the Lean theorems.
        if not any((-d) % t in u for d in u):
            continue
        hits.append(t)
        # The pairwise products are units, giving a lower bound for phi(t).
        if 2*len(u) > len({v*w % t for v in u for w in u}):
            primes = [q for q in divisors(t) if q > 1 and len(divisors(q)) == 2]
            phi = t
            for q in primes:
                phi = phi//q*(q-1)
            if 2*len(u) > phi:
                dense.append(t)
        j = growth_failure(p, t, len(a), len(u))
        if j:
            rotation.append((t, j))
    print(f"p={p} offsets={p//4} successes={len(hits)} first={hits[:1]}")
    print("Density violations", dense)
    print("Growth violations (t, j)", rotation)
    print("Sparse", not dense and not rotation)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, nargs="?", default=944329)
    report(parser.parse_args().p)
