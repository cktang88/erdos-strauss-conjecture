"""Keep the target residue when comparing products of prime factors."""
from itertools import product

from norm_rotation import divisors_of_square, negative, primes_of
from reserve_cover import divisors


def row(p, t):
    assert list(primes_of(p)) == [p] and p % 4 == 1
    assert t % 4 == 3 and negative(p, t)
    k = (p + t) // 4
    x = {d % t for d in divisors(k) if not negative(p, d)}
    products = {a * b % t for a in x for b in x}
    ratios = {a * pow(b, -1, t) % t for a in x for b in x}
    support = {d % t for d in divisors_of_square(k)}
    assert ((-k) % t in products) == ((-k) % t in support)
    assert ((-p) % t in ratios) == (-pow(4, -1, t) % t in support)
    return x, support


def compare():
    t = 19
    for p, a, b, hit in [(26209, 79, 83, True), (42169, 53, 199, False)]:
        assert (p % 840, p % t) == (169, 8) and p + t == 4 * a * b
        assert list(primes_of(a * b)) == [a, b]
        assert negative(p, a) and not negative(p, b)
        x, support = row(p, t)
        table = {(i, j): a**i * b**j % t for i, j in product(range(3), repeat=2)}
        assert set(table.values()) == support and len(support) == len(table)
        assert 17 not in support and (14 in support) == hit
        assert any((d + (p + 11) // 4) % 11 == 0 for d in divisors_of_square((p + 11) // 4))
        print(p, 'positive divisors mod 19', sorted(x), 'square support', sorted(support))


if __name__ == '__main__':
    compare()
    x, support = row(1129, 19)
    assert x == {1, 7} and 17 not in support and 14 in support
    for p, t, a, b in [(1129, 19, 1, 7), (2521, 205467, 319, 4727),
                        (4561, 330203, 1, 4923)]:
        k = (p + t) // 4
        assert negative(p, t) and 4 * k == p + t
        assert k % a == k % b == (a + p * b) % t == 0
        assert not negative(p, a) and not negative(p, b)
    assert list(primes_of(330203)) == [330203]
