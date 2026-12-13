# Independent checks of the two boundary examples

Both claims pass with the qualifications below. The enumerations are exact Python checks. The general arguments here are on paper.

## Rerouting a fixed norm at 2521

The short interval implies `2qW < p`. This independently enumerates the full interval with Euler's criterion, allowing composite labels.

```python
from math import isqrt
p = 2521
assert all(p % d for d in range(2, isqrt(p)+1))
count, hits = 0, []
for W in range(1, p//2+1):
    for q in range(1, p//(2*W)+1):
        s = 4*q*W-p
        if not 0 < s < p or pow(q, p//2, p) != p-1:
            continue
        count += 1
        for v in (1, 2, 3):
            if (p*p+4*q*v) % s == 0:
                hits.append((q, s, W, v))
assert count == 1439
assert sorted(hits) == [(38,1583,27,2), (94,111,7,2), (652,87,1,2)]
```

All three fail the original diagonal divisibility `v ∣ W²` because W is odd. The last also has `v > W` if one insists on the small complement. **None rules out a solution at that offset.** Keep `D = qv` and `P = qW` fixed. Since 2 is a square modulo 2521, replacing `(q,W,v)` by `(q/2,2W,2v)` preserves the negative character. Each now gives `r = W'²/v' = W²`.

| s | (p² + 4D)/s | (q′, W′, v′, r) | (4q′r + 1)/s |
|---:|---:|---|---:|
| 1583 | 4015 | (19, 54, 4, 729) | 35 |
| 111 | 57263 | (47, 14, 4, 49) | 83 |
| 87 | 73111 | (326, 2, 4, 1) | 15 |

In the last row the small orientation is r, as in [TwoResidues.row](../../ESC/TwoResidues.lean). A further rerouting gives the prime label 163 with `(W′, v′, r) = (4,8,2)`.

More generally, with positive P and D, a new label h dividing both gives `D/h ∣ (P/h)²` precisely when `hD ∣ P²`. Thus the first test is `D ∣ P²`, equivalently `v ∣ qW²`. If it passes, **all** feasible labels for this divisibility divide `G = gcd(P,D,P²/D)`, and every divisor of G works. For a prime with valuations e in P and d in D, its valuation in G is `min(d,2e-d)`, of the same parity as d.

In the short row for prime `p ≡ 1 mod 4`, assume also `s ∣ p²+4D`. Then `D ≡ −4P² mod s`, with P coprime to s and `s ≡ 3 mod 4`, so the Jacobi symbol of D modulo s is −1. Each prime dividing D divides P, hence [Row.transfer](../../ESC/SharedLabel.lean) and multiplicativity give the same sign modulo p. Consequently G has negative sign too, and one can even choose a prime h of negative sign. The quotient `r = P²/(hD)` satisfies `s ∣ 4hr+1` by cancelling D modulo s. This criterion still needs a norm with `D ∣ P²` and imposes no small bound on `D/h`.

## The family 3m for m dividing p + 1

Take prime `p ≡ 1 mod 24`, positive `m ≡ 1 mod 4` dividing `p+1` and `4K = p+3m`. Then 3 and m are coprime and `gcd(3m,pK)=1`. By [atOffset_iff_opposite](../../ESC/Saturation.lean), the offset succeeds exactly when two divisors of pK sum to zero modulo 3m. Write the divisors as `pⁱx,pʲy` with i,j in {0,1} and x,y dividing K individually. Since p is 1 modulo 3 and −1 modulo m, this requires

* `x+y ≡ 0 mod 3`, and
* `x ≡ ±y mod m`.

Conversely, use x,y when their sum vanishes modulo m and px,y when their difference vanishes. Coprimality combines the congruences. This includes m = 1 and does not require xy to divide K.

Suppose `R = (p+1)/2` is prime above 5. Then `R ≡ 1 mod 12`, and the only admissible m are 1 and R. For m = R we have `K = (5R−1)/4`. Opposite residues modulo 3 imply distinct divisors because 3 does not divide K. Order them x > y.

* If x = K, then y ≤ K/2 and `R < K+y < 2R`. The only possible positive difference divisible by R would force `y = K−R = (R−1)/4`. Such a y would divide R as well as K, impossible since `1 < y < R`.
* If both divisors are proper, each is below R. Their sum would have to be R. Writing x = K/a and y = K/b with `2 ≤ a < b` gives `1/a+1/b = 4R/(5R−1) > 4/5`. Only (2,3) can exceed this threshold, and equality to 5/6 would give R = 5.

For p = 1201, trial division confirms both p and R = 601 are prime. Enumerating the divisors of pK in pairs up to its square root gives the following complete supports, all disjoint from their negatives.

| s | K = (p+s)/4 | Divisor residues modulo s |
|---:|---:|---|
| 3 | 301 | 1 |
| 7 | 302 | 1, 2, 4 |
| 11 | 303 | 1, 2, 3, 4, 6 |
| 15 | 304 | 1, 2, 4, 8 |
| 1803 | 751 | 1, 451, 751, 1201 |

The row 1803 is outside the short interval but is still a valid AtOffset test. At offset 23, K = 306 and the divisors 1 and 9p of pK have sum divisible by 23. Thus 1201 defeats the indicated restricted tests while admitting a solution.

## Restricted multipliers at 21079081

[The script](../../scripts/norm_reroute.py) passes. Independently, SymPy 1.14 confirmed primality, least nonresidue 31 and roots 9475737 and 11603344. The nine forms give 53 distinct negative divisors and 106 distinct allowed multiples after the size cutoff. For each of the 318 pairs (q,v), factoring `p²+4qv` and checking its positive divisors `s < p` for `4q ∣ p+s` gave no hits. The excluded multiplier 657 gives the unique such s = 107 for v = 3, but `8021² ≡ 1 mod 3` so this is only a norm hit. Rerouting D = 1971 to **73, already among the 106**, succeeds with v = 27 outside the tested range, `72189² = 27·193009323` and `4·73·193009323 + 1 = 107·526717031`. The simultaneous miss concerns the initial multiplier and restricted v together.
