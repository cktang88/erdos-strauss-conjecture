"""Check the least splitting prime and the entire square coefficient class."""
from argparse import ArgumentParser
from collections import Counter
from math import isqrt

from sympy import divisors, primerange

from probe import primes_below, early, divisors_of_square


def seed(p):
    for q in primerange(3, isqrt((4*p-1)//3)+1):
        if q % 4 == 3 and pow(p, q//2, q) == q-1:
            x = pow(-p, (q+1)//4, q)
            i = (x if x % 2 == 0 else q-x)//2
            n = p + 4*i*i
            t = n//q
            assert 0 < 2*i < q and 3*i*i < p
            assert n == q*t and q <= t and t % 4 == 3
            return i, q, t
    raise AssertionError(p)


def witness(p, d, i):
    n = p + 4*d*i*i
    return next((q for q in divisors(n) if (q+1) % (4*d*i) == 0), None)


def first(p, d):
    for i in range(1, isqrt((p-1)//(3*d))+1):
        q = witness(p, d, i)
        if q is not None:
            return i, q, (p+4*d*i*i)//q
    return None


def survey(limit):
    c = Counter()
    for p in primes_below(limit):
        if early(p) or any((4*r+1) % 15 == 0 for r in divisors_of_square((p+15)//4)):
            continue
        c["eligible"] += 1
        i, q, t = seed(p)
        c["q alone"] += (q+1) % (4*i) == 0
        c["whole seed row"] += witness(p, 1, i) is not None
        if first(p, 1):
            c["square class"] += 1
        else:
            hit = first(p, 2)
            print("square miss", p, "seed", (i, q, t), "class 2", hit)
            c["additional class 2"] += hit is not None
    print(dict(c))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10**8)
    survey(parser.parse_args().limit)
