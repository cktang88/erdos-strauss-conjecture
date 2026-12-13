"""Test both orientations on the eleven_rescue.py misses through offset 23."""
from collections import Counter
from functools import lru_cache
from math import gcd

from sympy import divisors, factorint

from eleven_rescue import candidates, miss, rows
from fiber import divisors as expand


@lru_cache(None)
def witnesses(l, m, residue):
    """Dual divisors by root at l, lifting the specified residue modulo m."""
    if m*l % 4 != 3 or gcd(m, l) != 1:
        return {}
    h = (m*l+1)//4
    answer = {}
    for r in expand({q: 2*e for q, e in factorint(h).items()}):
        if (4*r+residue) % m or (16*r*r+44) % l:
            continue
        g = gcd(h, r)
        a, b = r//g, h//g
        d = g//a
        i = min(a, b)
        assert h == a*b*d and r == a*a*d and (a*a+44*b*b) % l == 0
        assert 16*(i*d)**2 <= 45*(m+1)**2*l
        assert ((16*i**4*d*d+44) if a <= b else (704*i**4*d*d+1)) % l == 0
        answer[-4*r % l] = r
    return answer


def test(p, labels, moduli):
    flags = set()
    for l in labels:
        if l <= 11:
            continue
        yes, no = set(), set()
        for m in moduli:
            hits = witnesses(l, m, p % m)
            if p % l in hits:
                yes.add(m)
            if -p % l in hits:
                no.add(m)
        if yes:
            flags.add('actual')
        if no:
            flags.add('opposite')
        if yes & no:
            flags.add('common')
        for m in yes:
            for n in no - {m}:
                assert abs(m-n) % gcd((m*l+1)//4, (n*l+1)//4) == 0
                flags.add('distinct')
    return flags


def main():
    totals = {b: Counter() for b in (165, 1155, 3465)}
    count = 0
    for p in candidates(10**9):
        if any(rows(p, 5)) or any(rows(p, 6)):
            continue
        item = miss(p)
        if not item:
            continue
        count += 1
        for bound, counter in totals.items():
            hits = test(p, item[2], divisors(bound))
            counter.update(hits)
            if 'distinct' in hits and 'common' not in hits:
                counter['new pairs'] += 1
    print('Inputs', count)
    for bound, counter in totals.items():
        print('Cofactors dividing', bound, sorted(counter.items()))


if __name__ == '__main__':
    main()
