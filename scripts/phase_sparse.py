"""Finite digit counts for the C1 addendum in programs/C.md, independent of the prime sieve."""

from itertools import product


def signed(triple):
    return {sum(a*b for a,b in zip(triple, eps)) % 13
            for eps in product((-1, 0, 1), repeat=3)}


left, right = (1, 5, 5), (1, 1, 5)
assert signed(left) == signed(right) == set(range(13))
digits = {sum(a*b for a,b in zip(left+right, eps))
          for eps in product((0, 1), repeat=6)}
assert digits == {a+5*b for a in range(4) for b in range(4)}


def transition(state):
    counts = [0, 0, 0]
    for r in range(13):
        out = {(s+c-r)//13 for s in digits for c in state if (s+c-r) % 13 == 0}
        assert out <= {0, 1}
        counts[len(out)] += 1
    return counts


assert transition({0}) == transition({1}) == [1, 8, 4]
assert transition({0, 1}) == [0, 6, 7]
assert (8*12 + 4*13, 6*12 + 7*13) == (148, 163)
single, double = 1, 0
residues = {0}
for depth in range(1, 10):
    single, double = 8*single + 6*double, 4*single + 7*double
    if depth <= 4:
        residues = {(13*a+b) % (13**depth) for a in residues for b in digits}
        assert len(residues) == single+double
N = single+double
assert N == 6_750_828_972
m = 3**6
assert 3*N*(m+1) < 2*m*13**9
print('13-adic digit states checked. N =', N)
print('Maximum occupancy at k = 6 is', N*((m+1)//2), 'out of', m*13**9)


def occupancy_slack(p, q):
    """Check all multipliers by a power table, independent of the reviewer's BFS."""
    from sympy import divisors, n_order
    x = (p+q)//4
    g = -p % q
    ng = int(n_order(g,q))
    gp = [pow(g,j,q) for j in range(ng)]
    lookup = {v:i for i,v in enumerate(gp)}
    slacks = []
    for Q in divisors(x):
        a = -int(Q) % q
        na = int(n_order(a,q))
        assert a*g*g % q != 1 and a*a*g % q != 1
        # Subtracting twice an order preserves parity. It is enough to
        # consider exponents in the closed intervals [-ord, ord].
        lengths = []
        for j in range(-na,na+1):
            t = lookup.get(pow(a,-j,q))
            if t is not None:
                lengths.extend(abs(j)+abs(k) for k in (t-ng,t,t+ng) if (j+k)%2)
        if not lengths:
            continue
        L = min(lengths)
        H = {pow(a,j,q)*v%q for v in gp for j in range(na)}
        D = {int(r % q) for r in divisors(x//Q)}
        max_occupied = max(len(D.intersection(u*h%q for h in H)) for u in D)
        slacks.append((L//2)*len(H)-L*max_occupied)
    return min(slacks)


for p,q,expected in [(8803369,199,1326), (1001547692209,371,84),
                     (100001296903369,327,268)]:
    actual = occupancy_slack(p,q)
    assert actual == expected
    print('All multipliers checked at',p,q,'minimum slack',actual)
