# Four primes missed by both remainder rules and the exact divisors

December 12, 2026 UTC. [Search and verifier](../scripts/blind.cpp) · [Definition of the rules](Remainder.md) · [Inverse test](reviews/Remainder.md)

**The proposed universal coverage fails.** At the prime $p=729242089$, $M=(p-1)/4=6\cdot30385087$. All eight exact indices $j\mid M$ fail the joined search. Both neighboring multiples fail for every $1\le j\le\lfloor\sqrt M\rfloor$ with $j\nmid M$. The prime itself is solvable. For instance $87\mid p+2$ and $8\mid87+1$, a Type II witness at $(u,a)=(2,1)$. The fixed row also works at $j=8$ with $r=5$, since $5\mid M+8$ and $31\mid M+8+5$.

These are computational counterexamples to a search restriction. They leave [the open implication](Pointwise.md) untouched because they have Type II solutions.

## Exact scope

I used the six Mordell classes modulo 840, removed successes at offsets 3, 7, 11 and 15, then applied the [joined search](../scripts/factor_pairs.py) to all exact divisors. For each remaining $p$, try both signs in [the remainder search](../scripts/remainder_probe.py) at all positive nondivisors $j\le\sqrt M$. A hit means **any** divisor $s\mid ap+u$ with $4ua\mid s+1$ or $4ua\mid s+p$. The search imposes no upper or lower bound on $s$ beyond positive divisibility.

Among primes below $8\cdot10^9$, 449,107 survived the four offsets. Of these, 969 missed the joined test, and exactly four missed the entire search. The following counts include one test per distinct odd divisor at each index, including repeated pairs at different indices. The column of distinct pairs deduplicates across both signs.

| $p$ | Exact indices | Nondivisor indices per sign | Distinct $(u,a)$ | Lower divisor tests | Upper divisor tests | Type II divisor of $p+2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 729242089 | 8 | 13498 | 26921 | 574256 | 577078 | 87 |
| 1232993689 | 16 | 17549 | 34995 | 791654 | 782232 | 471 |
| 1642843129 | 16 | 20258 | 40412 | 918794 | 933950 | 431 |
| 2494340809 | 32 | 24955 | 49805 | 1174902 | 1177806 | 951 |

At $729242089$, the lower and upper searches generate 13,479 and 13,476 distinct pairs respectively. Only 75 of the 26,996 total pair occurrences repeat a previous pair after combining the signs. Heavy repetition is unnecessary for failure.

## A structural omission

For $p=2494340809$, a valid `ShortPair` is $(u,a,s)=(7,13,131)$. Indeed $13p+7=131\cdot247530004$, $s+p=4\cdot7\cdot13\cdot6852585$, and $M\bmod91=58$. This pair satisfies the intrinsic restrictions $u<a$, $\gcd(u,a)=1$ and $4\mid u+a$. Yet it is excluded **even without the upper limit on $j$**. Both division identities require

$$j\mid F=(13p+7)/4=89\cdot131\cdot695309,\qquad 4j\equiv\pm1\pmod{13}.$$

The three factors displayed are prime. Over all eight divisors the residues $4j\bmod13$ form $\{3,4,5,7\}$. Thus this witness is inaccessible for either sign. This does not exclude other witnesses at larger indices.

Allowing any common divisor of the raw coefficients in place of the full gcd also cannot rescue any of the four misses in the tested range. It merely changes a reduced pair $(u,a)$ to $(cu,ca)$ with $1\le c\le4j+1<p$. If $s\mid c(ap+u)$ and $4c^2ua$ divides $s+1$ or $s+p$, then $\gcd(s,c)=1$ by primality of $p$. Hence $s\mid ap+u$ and the original reduced test already succeeds.

## Reproduction

Run from the repository root with a C++17 compiler supporting unsigned 128-bit integers.

```sh
g++ -O3 -std=c++17 scripts/blind.cpp -o /tmp/blind
/tmp/blind --verify 729242089
/tmp/blind --verify 1232993689
/tmp/blind --verify 1642843129
/tmp/blind --verify 2494340809
/tmp/blind 2 8000000000
```

The scan uses half-open intervals and reports cumulative totals after each residue class. It sieves $p=840n+\rho$ for primality and removes $p$ where $M+1$ has a prime factor $2\pmod3$ or $M+2$ has a prime factor $3,5,6\pmod7$. By [the early criteria](Mordell.md) these exclusions are exact. Both numbers already have positive quadratic character at the respective moduli, so any forbidden prime factor above the square root must be accompanied by a smaller one. The primes 2, 3, 5, 7 cannot be forbidden factors here by the six classes. Offsets 11 and 15 are tested directly. The scan saves time by using the [two nonredundant exact tests](reviews/Complementary.md).

The separate `--verify` path uses trial division for primality, all four early offsets, all joined tests, and the odd part $f$ of $ap+u$ computed from the reduced pair. It enumerates the divisors of $\gcd(j,f)$ and $f/\gcd(j,f)$ and deduplicates their products. This path avoids computing $ak\pm u$ in the remainder loop. I independently repeated all four checks with SymPy, factoring each odd part directly. The counts agreed. The following snippet reproduces that separate calculation for one prime.

```python
from math import gcd, isqrt
from sympy import divisors, isprime

p = 729242089
assert isprime(p)
M = p//4
for j in set(divisors(M)) | {1, 2, 3, 4}:
    x, q = M+j, 4*j-1
    assert all((x+r) % q and (4*r+1) % q for r in divisors(x*x))
    if M % j == 0:
        assert all((p+4*r) % q for r in divisors(j*j))
        assert all((s+1) % (4*q) and (s+p) % (4*q)
                   for F in (p+q, q*p+1) for s in divisors(F))
counts = [0, 0]
for j in range(1, isqrt(M)+1):
    r = M % j
    if not r:
        continue
    for side, (U, A) in enumerate(((4*r+1, 4*j-1), (4*(j-r)-1, 4*j+1))):
        g = gcd(U, A)
        u, a = U//g, A//g
        F = a*p+u
        ds = divisors(F//(F & -F))
        assert all((s+1) % (4*u*a) and (s+p) % (4*u*a) for s in ds)
        counts[side] += len(ds)
print(counts)
```

## Adding all products dividing 6

All four missed primes have $p\equiv289,529\pmod{840}$ and the last column above gives a hit at $(2,1)$. I searched these **two classes only** up to $10^{12}$, adding the two linear tests for all positive ordered pairs with $ua\mid6$. Since $p\equiv1\pmod{24}$, these two targets coincide. The extra tests can be run first.

```sh
/tmp/blind 2 100000000000 strong
/tmp/blind 100000000000 1000000000000 strong
```

| Interval | Survive four offsets and $ua\mid6$ tests | Also miss joined | Also miss both signs |
|---|---:|---:|---:|
| $[2,10^{11})$ | 4773 | 83 | 0 |
| $[10^{11},10^{12})$ | 20411 | 258 | 0 |

The stronger search discards an input early when a prime factor already supplies the required divisor, either itself or via its complement. For example $p+2$ and $2p+1$ are both $3\pmod8$. A prime factor $7\pmod8$ works directly, and one $5\pmod8$ has complement $7\pmod8$. Similarly $p+6,6p+1$ are $7\pmod{24}$ and factors $17,23\pmod{24}$ suffice. For $2p+3,3p+2$ the corresponding residues are $19,23$. A prime $14\pmod{15}$ dividing $p+15$ also supplies an opposite divisor at offset 15. All survivors receive the full divisor tests. This finite check leaves the enlarged family open.

## External comparisons

The December 12 scan covered arXiv, OpenAlex, GitHub repositories, Lean projects and notebook searches. [Dahan's normal forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/tree/4f95205fcdc13e2dfe03601e460ffb5ef816584e) allow general pairs. [Bebeshin](https://doi.org/10.5281/zenodo.24618672) prescribes patterns at nonresidue shifts. [Hughes](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) studies fixed shifts and [Murakami](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c/lean/quarter-range) bounds Type II witness depth conditionally. The [notebook repository](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) reports finite searches. Those statements concern distinct parameter restrictions. The present test uses the local definitions at repository revision `dbf61a1`.
