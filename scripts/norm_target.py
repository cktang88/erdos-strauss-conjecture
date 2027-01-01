"""Rational lower bounds for the target-only signed norm test, using SymPy."""
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, prod
from sympy import divisors, factorint, isprime, primitive_root

SCALE = 10**12
PI_LO = Fraction(3141592653589793, 10**15)
PI_HI = PI_LO + Fraction(1, 10**15)


def verify_pi_bounds():
    # Machin's formula and alternating arctangent series.
    def atan_bounds(t):
        def partial(n):
            return sum(Fraction((-1)**j, t**(2*j+1)*(2*j+1)) for j in range(n))
        return partial(16), partial(17)
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    assert PI_LO < 16*a-4*d < 16*b-4*c < PI_HI


@lru_cache(None)
def magnitude(j, n):
    """Enclose SCALE*cos(pi*j/n) on the first quadrant."""
    assert 0 <= 2*j <= n
    if 2*j == n:
        return 0, 0
    def series(x, k):
        return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(k+1))
    lo = series(PI_HI*j/n, 9)*SCALE
    hi = series(PI_LO*j/n, 10)*SCALE
    return max(0, lo//1), min(SCALE, -(-hi//1))


def certify(p, q):
    assert isprime(p) and isprime(q) and p % 4 == 1 and q % 4 == 3
    assert pow(p, (q-1)//2, q) == q-1
    N, n = p*p+4*q, q-1
    g0 = int(primitive_root(q))**2 % q
    g = next(x for x in range(g0, 4*q, q) if x % 4 == 3)
    index = {pow(g, h, 4*q): h for h in range(n)}
    assert len(index) == n
    b = index[-p % (4*q)]
    factors = [int(r) for r, e in factorint(N).items() for _ in range(e)]
    labels = [index[r % (4*q)] for r in factors]
    phase, remainder = divmod(sum(labels)-2*b, n)
    assert not remainder
    one = SCALE**len(labels)
    bounds = []
    for h in range(1, n//2+1):
        mult = 1 if 2*h == n else 2
        intervals = [magnitude(min(h*a % n, -h*a % n), n) for a in labels]
        lower = prod(c[0] for c in intervals)
        upper = prod(c[1] for c in intervals)
        bounds.append((upper, lower, h, mult))
    margin = one-sum(upper*mult for upper, _, _, mult in bounds)
    assert margin <= 0
    used = 0
    for upper, lower, h, mult in sorted(bounds, reverse=True):
        # Each cosine has sign (-1)^nearest_integer(h*a/n), unless zero.
        negative = (phase*h+sum((2*h*a+n)//(2*n) for a in labels)) % 2
        if not negative:
            margin += (upper+lower)*mult
        used += mult
        if margin > 0:
            break
    assert margin > 0 and used < n-1

    # Independent enumeration takes place only after the certificate.
    ds = divisors(N)
    targets = [s for s in ds if (s+p) % (4*q) == 0]
    assert targets
    # Exact count with repeated occurrences (independent of the logs).
    residues = [1]
    for r in factors:
        residues += [v*r % (4*q) for v in residues]
    assert margin*2**len(labels) <= n*one*residues.count(-p % (4*q))
    support = len({d % (4*q) for d in ds})
    assert support < n
    s = targets[0]
    a, v = (p+s)//(4*q), (p+N//s)//(4*q)
    x, y, z = q*a, q*v, p*q*a*v
    assert gcd(x, y, z) == q and 4*x*y*z == p*(x*y+x*z+y*z)
    t, i = (p+q)//4, (q+1)//4
    direct = any((t+d) % q == 0 or (4*d+1) % q == 0 for d in divisors(t*t))
    dual = any((p+4*d) % q == 0 for d in divisors(i*i))
    print(p, q, 'signed', used, 'of', n-1, 'support', support, 'of', n,
          's', s, 'direct', direct, 'dual', dual, 'triple', (x, y, z),
          'offset index', i, 'norm divisors', len(ds), 's prime', isprime(s))


if __name__ == '__main__':
    verify_pi_bounds()
    for p, q in [(8803369, 311), (1001547692209, 67), (1001547692209, 131),
                 (100001296903369, 3191), (100001296903369, 6271)]:
        certify(p, q)
