"""Test the two progressions of ESC.Inverse on specified primes or a sample."""
from argparse import ArgumentParser
from math import isqrt

from factor_pairs import offset
from probe import early, primes_below
from rank_probe import divisors, residual_prime


def lift_divisors(g, c, z, root=None):
    """Enumerate a=c+k*z dividing g, k>0 and g/a>=11, without factoring g."""
    if root is None:
        root = isqrt(g)
    start = 11+(-4*g*g-11) % z
    for d in range(start, min(root, g//(c+z))+1, z):
        if g % d == 0:
            yield g//d
    # The remaining pairs have d>root, hence a<=g//(root+1).
    for a in range(c+z, g//max(11, root+1)+1, z):
        if g % a == 0:
            yield a


def rows(p, cap, table):
    inv = [0, 1]
    if table:
        inv4 = (3*p+1)//4
    for g in range(1, min(p//2, cap)+1):
        m = 4*g
        r = (-p) % m
        if table:
            if g > 1:
                inv.append((-(p//g)*inv[p % g]) % p)
            h = inv4*inv[g] % p
            t = (m*h-1)//p
        else:
            t = pow(r, -1, m)
        c = r*t//m
        assert c > 0 and 0 < t < m and r*t == m*c+1
        yield g, r, t, c


def first_hit(p, cap, allow_lift=True, table=False):
    """p must be a four-offset survivor. A miss refers only to this cap."""
    return first_in_rows(p, rows(p, cap, table), allow_lift)


def first_in_rows(p, data, allow_lift=True):
    """Consume consecutive rows starting at g=1 (including streamed batches)."""
    root = 0
    for g, r, t, c in data:
        if (root+1)**2 <= g:
            root += 1
        m = 4*g
        if g % c == 0:
            result = (g, r, t, c, c, r, t)
        elif allow_lift and 22*c < g:
            for step in (r, t):
                a = next(lift_divisors(g, c, step, root), None)
                if a is not None:
                    lifted = m*((a-c)//step)
                    s, e = (r, t+lifted) if step == r else (r+lifted, t)
                    result = (g, r, t, c, a, s, e)
                    break
            else:
                continue
        else:
            continue
        triple(p, result)
        return result
    return None


def triple(p, result):
    g, _, _, _, a, s, e = result
    m = 4*g
    d, u = g//a, (s+p)//m
    assert s*e == m*a+1 and s+p == m*u and d*a == g
    v = (a*p+u)//s
    assert s*v == a*p+u
    x, y, z = d*u*v, p*d*a*v, d*a*u
    assert min(x, y, z) > 0 and 4*x*y*z == p*(x*y+x*z+y*z)
    return x, y, z


def crosscheck():
    """Compare every lift with enumeration, including g beyond the first hit."""
    count = 0
    for p in (1201, 2521, 9666001, 37322401, 729242089, 2494340809):
        cap = min(p//2, 10000)
        direct = list(rows(p, cap, False))
        assert direct == list(rows(p, cap, True))
        for g, r, t, c in direct:
            for z in (r, t):
                expected = sorted(a for a in divisors(g) if c < a <= g//11 and (a-c) % z == 0)
                assert expected == sorted(lift_divisors(g, c, z))
                count += 1
    print("lift progressions checked", count)


def sample(bound, cap, table=False):
    total = lifted = misses = direct_misses = 0
    latest, latest_direct = (0, None), (0, None)
    for p in primes_below(bound):
        if early(p) or offset(p, 4):
            continue
        total += 1
        data = first_hit(p, cap, table=table)
        if not data:
            misses += 1
            direct_misses += 1
            continue
        latest = max(latest, (data[0], p))
        if data[3] != data[4]:
            lifted += 1
            data = first_hit(p, cap, False, table=table)
        if data:
            latest_direct = max(latest_direct, (data[0], p))
        else:
            direct_misses += 1
    print("sample", total, "first uses lift", lifted, "misses through cap", misses)
    print("largest first (g,p)", latest, "direct only", latest_direct,
          "direct misses through cap", direct_misses)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*")
    parser.add_argument("--bound", type=int, default=10**7)
    parser.add_argument("--cap", type=int, default=10000)
    parser.add_argument("--table", action="store_true", help="cache inverses modulo p")
    parser.add_argument("--check", action="store_true", help="cross-check both implementations")
    args = parser.parse_args()
    if args.check:
        crosscheck()
    if args.primes:
        for prime in args.primes:
            if not residual_prime(prime) or offset(prime, 4):
                parser.error(f"{prime} must be a prime surviving the four offsets")
            print(prime, first_hit(prime, args.cap, table=args.table))
    else:
        sample(args.bound, args.cap, args.table)
