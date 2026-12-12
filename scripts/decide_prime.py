"""Search a prime input by the two tests of ESC.Inverse.mordell_iff.

Positive answers include the actual denominators. Check any missing answer
independently. The Python implementation itself has not been verified in Lean.
"""
from argparse import ArgumentParser
from math import isqrt

from inverse_probe import first_in_rows, rows, triple

MORDELL = {1, 121, 169, 289, 361, 529}


def is_prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def square_divisors(n):
    """Stream divisors of n² with a mixed-radix counter, n positive."""
    factors = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            limit = 1
            while n % q == 0:
                n //= q
                limit *= q*q
            factors.append((q, limit))
        q = 3 if q == 2 else q+2
    if n > 1:
        factors.append((n, n*n))
    powers = [1]*len(factors)
    d = 1
    while True:
        yield d
        for i, (q, limit) in enumerate(factors):
            if powers[i] < limit:
                powers[i] *= q
                d *= q
                break
            d //= limit
            powers[i] = 1
        else:
            return


def fixed(p, i, both=False):
    x, s = p//4+i, 4*i-1
    for c in square_divisors(x):
        if (x+c) % s == 0:
            return x, p*(x+c)//s, p*(x+x*x//c)//s
        if both and (4*c+1) % s == 0:
            return x, (p*x+p*p*c)//s, (p*x+x*x//c)//s


def quick(p):
    for i in range(1, isqrt(p//12)+1):
        for r in square_divisors(i):
            if (p+4*r) % (4*i-1) == 0:
                x = (p*i+r)//(4*i-1)
                return x, p*i, p*(x*i//r)
        result = fixed(p, i)
        if result:
            return result


def stream_rows(p):
    """Compute g^-1 mod p using one Fermat inversion per batch."""
    size, inv4 = p.bit_length(), (3*p+1)//4
    for lo in range(1, p//2+1, size):
        prefix = [1]
        for g in range(lo, min(p//2+1, lo+size)):
            prefix.append(prefix[-1]*g % p)
        inv = pow(prefix.pop(), p-2, p)
        for j in reversed(range(len(prefix))):
            prefix[j] = prefix[j]*inv % p
            inv = inv*(lo+j) % p
        for g, ig in enumerate(prefix, lo):
            r = -p % (4*g)
            t = (4*g*(ig*inv4 % p)-1)//p
            yield g, r, t, r*t//(4*g)


def inverse(p):
    result = first_in_rows(p, stream_rows(p))
    return triple(p, result) if result else None


def search(p, inverse_first):
    if p == 2:
        return 1, 2, 2
    if p % 4 == 3:
        x = (p+1)//4
        return x, 2*p*x, 2*p*x
    if p % 840 not in MORDELL:
        # Failure at 3 and 7 would force Mordell membership.
        result = fixed(p, 1, True) or fixed(p, 2, True)
        if result is None:
            raise ArithmeticError(f"unexpected early failure at {p}")
        return result
    if inverse_first:
        return inverse(p) or quick(p)
    return quick(p) or inverse(p)


def decide(p, inverse_first=False):
    if not is_prime(p):
        raise ValueError(f"expected a prime, received {p}")
    result = search(p, inverse_first)
    if result:
        x, y, z = result
        if min(result) <= 0 or 4*x*y*z != p*(x*y+x*z+y*z):
            raise ArithmeticError(f"invalid triple at {p}")
    return result


def check():
    from probe import divisors_of_square
    for n in range(1, 2001):
        assert sorted(square_divisors(n)) == sorted(divisors_of_square(n))
    tested = row_count = 0
    for p in range(2, 100000):
        if not is_prime(p):
            continue
        if not decide(p) or not decide(p, True):
            raise ArithmeticError(f"missing triple for {p}")
        tested += 1
        if p % 4 == 1 and p < 5000:
            for batch, direct in zip(stream_rows(p), rows(p, p//2, False), strict=True):
                assert batch == direct
                row_count += 1
    for p in (9666001, 37322401, 729242089, 1232993689, 1642843129, 2494340809):
        assert decide(p) and decide(p, True)
    print(tested, "small primes in both orders,", row_count, "rows and 6 regression primes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="*")
    parser.add_argument("--inverse-first", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        if not __debug__:
            parser.error("enable assertions to run the checks")
        check()
    elif not args.primes:
        parser.error("provide primes or --check")
    for p in args.primes:
        try:
            print(p, decide(p, args.inverse_first) or "no hit, needs independent verification")
        except ValueError as err:
            parser.error(str(err))
