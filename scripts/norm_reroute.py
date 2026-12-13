"""Controls for the initial multiplier and the final prime in NormReroute."""
from math import gcd
from norm_rotation import divisors_of_square, negative, primes_of


def short_trials(p, multipliers):
    """All negative trials with v in {1,2,3}, before any diagonal check."""
    for q in sorted(multipliers):
        if not negative(p, q):
            continue
        for w in range(p // (4*q) + 1, (2*p - 1) // (4*q) + 1):
            s = 4*q*w - p
            for v in (1, 2, 3):
                if (p*p + 4*q*v) % s == 0:
                    yield q, s, w, v


def check_route(p, trial, h):
    q, s, w, v = trial
    k, d = q*w, q*v
    assert p+s == 4*k and 0 < s < p and (p*p+4*d) % s == 0
    assert list(primes_of(h)) == [h] and negative(p, h)
    assert k % h == d % h == k**2 % (h*d) == 0
    r = k**2 // (h*d)
    assert (4*h*r + 1) % s == 0 and (k//h)**2 == r*(d//h)
    return k//h, d//h, r


def main():
    p = 2521
    assert list(primes_of(p)) == [p]
    trials = list(short_trials(p, range(1, p//2+1)))
    assert trials == [(38, 1583, 27, 2), (94, 111, 7, 2), (652, 87, 1, 2)]
    assert all(w*w % v for _, _, w, v in trials)
    assert [check_route(p, row, h) for row, h in zip(trials, (19, 47, 163))] == [
        (54, 4, 729), (14, 4, 49), (4, 8, 2)]
    print(p, 'all three failed diagonals can be recovered')

    p, e, u = 21079081, 31, 9475737
    assert list(primes_of(p)) == [p]
    assert e == next(i for i in range(2, p) if negative(p, i))
    assert (u*u+5*e*e) % p == 0 and gcd(e, u) == gcd(e, p-u) == 1
    forms = {e} | {abs(2*e+j*x) for x in (u, p-u) for j in (-3, -1, 1, 3)}
    candidates = {a*d for f in forms for d in divisors_of_square(f)
                  if f % d == 0 and negative(p, d)
                  for a in (1, 2, 3) if 2*a*d < p}
    assert len(candidates) == 106 and all(negative(p, q) for q in candidates)
    assert not list(short_trials(p, candidates))
    k, d = (p+107)//4, 73*27
    g = gcd(k, d)
    assert (g, k//g, d//g) == (657, 8021, 3) and g not in candidates
    trial = (g, 107, k//g, d//g)
    assert trial in short_trials(p, [g])
    assert check_route(p, trial, 73) == (72189, 27, 193009323)
    print(p, '106 restricted multipliers miss. The same norm uses trial 657 and prime 73.')


if __name__ == '__main__':
    main()
