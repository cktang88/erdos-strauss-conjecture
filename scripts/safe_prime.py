"""Test safe-prime norm divisors for the input cohort of large_g.py."""
from collections import Counter
from itertools import combinations_with_replacement
from math import prod

from sympy import factorint, isprime

from fiber import divisors
from large_g import first_rescue
from probe import divisors_of_square, early, primes_below

SAFE = (11, 23, 47, 59, 83, 107)


def direction(r, q):
    return min(r % q, pow(r, -1, q))


def scores(f, q):
    """Original score, then parity-aware and two-factor Cauchy-Davenport bounds."""
    even, odd = [], []
    toggle = False
    for r, e in f.items():
        if r % q == 1:
            toggle |= r % 4 == 3
        else:
            (even if r % 4 == 1 else odd).extend([r % q] * e)
    E, O = len(even), len(odd)
    assert 3 in odd
    basic = E + (O-1)//2
    if toggle:
        parity = E + O
    else:
        assert O % 2 == 0
        # If every odd factor is in {3, 1/3}, parity of the inverse count matters.
        inv = pow(3, -1, q)
        flexible = any(r not in (3, inv) for r in odd) or odd.count(inv) % 2 == 1
        parity = basic + int(flexible)
    free = even + odd if toggle else even
    largest = max(Counter(direction(r, q) for r in free).values(), default=0)
    return basic, parity, parity + min(len(free)//2, len(free)-largest)


def classify():
    """All obstruction lists for N/15 after deleting 1 mod 44, up to length six."""
    lists = {}
    for t in (27, 31):
        forbidden = {t*pow(d, -1, 44) % 44 for d in (1, 3, 5, 15)}
        alphabet = {pow(3, i, 44) for i in range(10)} - forbidden - {1}
        lists[t] = set()
        for n in range(1, 7):
            for rs in combinations_with_replacement(sorted(alphabet), n):
                support = {1}
                for r in rs:
                    support |= {a*r % 44 for a in support}
                if support.isdisjoint(forbidden):
                    if n == 6:
                        assert t == 31 and rs == (23,)*6
                    elif prod(rs)*15 % 44 == t*t % 44:
                        lists[t].add(rs)
        print('T', t, 'exceptions through length five', sorted(lists[t]))
    return lists


def test(p, q, lists):
    m, h = 4*q, q//2
    N = p*p+m
    f = factorint(N)
    assert prod(r**e for r, e in f.items()) == N
    assert all(isprime(r) and pow(r, h, q) == 1 for r in f)
    target = -p % m
    group = {pow(3, j, m) for j in range(2*h)}
    assert len(group) == 2*h and target in group and all(r % m in group for r in f)
    ds = divisors(f)
    residues = {s % m for s in ds if s % 4 == 3}
    basic, parity, paired = scores(f, q)
    assert basic <= parity <= paired and min(h, paired + 1) <= len(residues)
    flags = {'eligible', 'subgroup'}
    for score, name in zip((basic, parity, paired), ('basic', 'parity', 'paired')):
        if score >= h-1:
            flags.add(name)
    if len(residues) == h:
        flags.add('full')
    if target in residues:
        flags.add('match')
        s = min(d for d in ds if d % m == target)
        w = N//s
        assert w % m == target
        a, v = (s+p)//m, (w+p)//m
        assert m*a*v == p*(a+v)+1
    else:
        assert len(residues) % 2 == 0 and 'full' not in flags
    if q == 11:
        assert target in lists and N % 15 == 0
        assert ('full' in flags) == ('match' in flags)
        f[3] -= 1
        f[5] -= 1
        rs = tuple(sorted(r % m for r in f if r % m != 1 for _ in range(f[r])))
        pure = target == 31 and len(rs) % 2 == 1 and set(rs) == {23}
        assert ('match' not in flags) == (pure or rs in lists[target])
        if pure:
            flags.add('pure')
    return flags


def survey():
    lists = classify()
    rows = {q: Counter() for q in SAFE}
    inputs, kinds, first = Counter(), Counter(), Counter()
    latest = (0, 0, 0, 0)
    for q in SAFE:
        assert isprime(q) and isprime(q//2)
    for p in primes_below(10**7):
        if early(p) or any((4*d+1) % 15 == 0 for d in divisors_of_square((p+15)//4)):
            continue
        marks = {'examined'}
        for q in SAFE:
            if 4*q >= p or pow(q, (p-1)//2, p) != p-1:
                continue
            flags = test(p, q, lists)
            rows[q].update(flags)
            marks.update(flags)
        inputs.update(marks)
        if 'match' not in marks:
            h, dual, fixed = first_rescue(p)
            kinds['both' if dual and fixed else 'dual' if dual else 'fixed'] += 1
            first[h] += 1
            latest = max(latest, (h, p, dual, fixed))
    assert inputs['examined'] == 1732
    keys = ('eligible', 'subgroup', 'basic', 'parity', 'paired', 'full', 'match')
    print('q', *keys)
    for label, c in [*rows.items(), ('Total', sum(rows.values(), Counter())), ('Inputs', inputs)]:
        print(label, *(c[k] for k in keys))
    print('Pure 23 exceptions', inputs['pure'])
    print('Miss first rescue', sorted(kinds.items()))
    print('Miss first index', sorted(first.items()))
    print('Latest first rescue (h, p, dual, fixed)', latest)


if __name__ == '__main__':
    survey()
