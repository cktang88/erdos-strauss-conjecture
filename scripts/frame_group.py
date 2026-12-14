"""Finite permutation certificates for the obstruction to arbitrary frame words."""
from collections import defaultdict
from functools import lru_cache
from math import gcd, lcm

from gaussian_paths import reps
from least_supplier import triples
from matrix_transfer import initial
from probe import early
from reserve_cover import divisors

divs = lru_cache(None)(divisors)


def candidates(p, solutions):
    """All transfer matrices before the scale and sum tests, with a witness if any."""
    for x in sorted({x for sol in solutions for x in sol if x % 3 == 0}):
        t = 4*x - p
        assert t > 0 and t % 12 == 11
        right = defaultdict(list)
        for F in divs(p*x):
            right[F % t].append(F)
        for E in divs(4*p*x//3):
            if gcd(E, t) != 1:
                continue
            for F in right.get(pow(E, -1, t), ()):
                q = (E*F - 1)//t
                assert E*F - q*t == 1
                K, rem = divmod(4*p*x, lcm(3*E, 4*F))
                assert not rem
                hit = next(((a, b) for a in divs(K) for b in divs(K//a)
                            if (E*a + b) % t == 0), None)
                yield (E, q, t, F), hit


def word(matrix):
    """Factor a nonnegative unimodular matrix in PSL₂(Z), using S and R = ST."""
    a, b, c, d = matrix
    assert a*d - b*c == 1 and min(matrix) >= 0
    letters = []
    while b or c:
        if a >= b and c >= d:
            a -= b
            c -= d
            letters.append('srr')  # remove a lower shear from the right
        else:
            assert b >= a and d >= c
            b -= a
            d -= c
            letters.append('sr')   # remove an upper shear from the right
    assert a == d == 1
    return ''.join(reversed(letters))


def action(words):
    """Make requested loops at 0, identify duplicate transitions, then check the action."""
    edges = []
    parent = [0]

    def new():
        parent.append(len(parent))
        return len(parent) - 1

    def find(x):
        while x != parent[x]:
            x = parent[x]
        return x

    def join(x, y):
        x, y = sorted((find(x), find(y)))
        parent[y] = x
        return x != y

    for w in words:
        i = 0
        for letter in w:
            j = new()
            if letter == 's':
                edges.extend([(i, 's', j), (j, 's', i)])
            else:
                assert letter == 'r'
                k = new()
                edges.extend([(i, 'r', j), (j, 'r', k), (k, 'r', i)])
            i = j
        join(i, 0)
    changed = True
    while changed:
        changed = False
        table = {}
        for i, letter, j in edges:
            changed |= join(table.setdefault((find(i), letter), find(j)), j)
    states = {find(i) for i in range(len(parent))}
    table = {(find(i), l): find(j) for i, l, j in edges}

    def act(w, i=0):
        for letter in w:
            i = table.get((i, letter), i)
        return i

    assert all(act('ss', i) == act('rrr', i) == i for i in states)
    assert all(act(w) == 0 for w in words)
    return act, len(states)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked")
    p = 18481
    assert not early(p)
    assert all(list(reps(n)) for n in (p, p+1, p+4, 4*p+1))
    solutions = list(triples(p, 4))
    data = list(candidates(p, solutions))
    good = {m for m, hit in data if hit}
    assert (len(solutions), len(data), len(good)) == (41, 195, 23)
    assert (1, 0, 59, 1) in good
    assert all(((E-F)**2 + (q+t)**2) % p for E, q, t, F in good)
    for seed in (p, 12049):
        frames = set(initial(seed))
        assert len(frames) == 40
        act, size = action(['s'] + [word(m) for m in sorted(frames)])
        moved = sum(act(word(m)) != 0 for m in good)
        print(seed, size, moved)
        assert (size, moved) == ((783, 23) if seed == p else (381, 23))
