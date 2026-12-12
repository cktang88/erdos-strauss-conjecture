# Review of the bounded endpoint and the three Type II searches

**December 12, 2026 UTC.** I found no gap in [Endpoints.lean](../../ESC/Endpoints.lean) or [rotation.py](../../scripts/rotation.py), SHA-256 prefixes `a4e171926e83` and `32d69548aae9`. I wrote the [third-row cutoff](../../ESC/TwoShift.lean), so this review covers the endpoint, the script and their use with the rank tests. [Separate review of the cutoff](TwoShift.md).

## Logic and bounds

The equation $4ua\mid s+p$ gives $4ua\le s+p<2p$. This justifies the strict upper bound in `Isolated.pairHit`. Dropping the exchange condition introduces no false positives because any remaining pair gives a Type I solution by the linear sieve. The converse needs the residual and full Type II failure hypotheses. Under them a solution gives an isolated pair. The extra offset restriction $s\ge19$ uses the exclusion at 15 proved in [Focus](../../ESC/Focus.lean). Neither direction of the local equivalence assumes sparsity.

Negating the universal implication `Focus` supplies a prime with all four filters and no isolated pair. A pair there would yield a solution, hence an isolated pair. Conversely any isolated pair gives a pair, so an exhausted pair search suffices **with** the four filters. The equivalence proves neither the existence nor the impossibility of such a prime. The five endpoint theorems checked with Lean 4.36.0 reported only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Rotation script

For a prime $p\equiv1\pmod4$ the loop $t=3,7,\dots,p-2$ gives exactly the positive offsets below $p$ with integral $x=(p+t)/4$. Each has $\gcd(t,px)=1$, since $t$ is odd and smaller than $p$. Thus $U=D_t(px)=A\cup pA$, where $A=D_t(x)$, and all products of elements of $U$ are units. Counting those products gives a lower bound for $\varphi(t)$, so skipping the totient calculation when $2|U|\le|UU|$ is sound. Skipping offsets without opposite residues uses [the proved inequalities](../../ESC/Focus.lean).

The growth violation is $j(|U|-|A|)<|U|$ with $p^j\equiv-1\pmod t$. The left side is nondecreasing. The first return to $1$ ends the cycle by $\varphi(t)\le t$ even for composite $t$. Either stopping rule preserves the first violation.

For all 80 eligible primes below 1,000 I compared the script output against trial divisors of $px$, direct counts of units and every exponent $1\le j\le t$. The comparisons agreed on all 9,137 offsets, including 971 successes, 354 density violations and 200 growth violations. Running the default $944329$ gave 236,082 offsets and 64 successes starting at 47, with no violations, matching the [independent order computation](Focus.md). Sparsity alone allows solutions.

## Three-row comparison and a fourth coefficient rank

The first two rows in the [rank note](../Rank.md) and the [factor row](../TwoShift.md) can behave very differently. The table gives the first ordinary index $i$, the first factor index $w$ with one pair $(h,k)$, and the number of initial indices missed by **all three**. The rank orders squarefree nonresidues by value.

| $p$ | $i$ | $w$ | $(h,k)$ | Initial misses | Failed $d$ | First successful $(d,a,s)$ |
|---:|---:|---:|---:|---:|---|---|
| 166184929 | 23 | 1 | (32,1308543) | 0 | 43,47 | (59,2,135) |
| 175948081 | 18 | 3 | (750,176007) | 2 | 31,37 | (62,158984,21192079) |
| 4779889 | 8 | 8 | (8,1233520) | 7 | 19,31 | (38,8,207) |
| 9959041 | 8 | 9 | (15,1519176) | 7 | 31,43 | (47,3965,5694779) |
| 102298249 | 6 | 6 | (6,26686500) | 5 | 23,37,43 | (46,609816,9907895) |

In particular, **rank four is necessary at $102298249$ after five simultaneous misses**. All five primes pass `QuickII`. These examples leave the implication with complete failure untouched.

I searched for additional examples by screening primes $p\equiv1\pmod{24}$ below $5\cdot10^8$ for early misses and then testing increasing coefficients. The claims concern the displayed inputs only. To reproduce the rank and two-row checks, pass the table's primes to [rank_probe.py](../../scripts/rank_probe.py). At $4779889$ that script finds $a=15724$, and the [direct search](../../scripts/probe.py) instead finds $a=8$ at the same $s=207$. I verified both smaller rank-three examples by the direct search as well. For the rank-four case I independently enumerated every $1\le a<p/(2d)$ and every $15\le s<p$ with $s\equiv-p\pmod{4ad}$, checking $s\mid4a^2d+1$. For $d=23,37,43,46$ there were respectively 17,193,183, 10,359,018, 8,824,209 and 8,211,237 candidates, with hit counts $0,0,0,1$.

For the factor check, enumerate smaller factors, including composites. Reversal preserves $w\mid h^2$ since the complementary multiplier is $-h$ modulo $w$.

```python
from math import isqrt
from scripts.rank_probe import first_ii, residual_prime

for p in (166184929, 175948081, 4779889, 9959041, 102298249):
    assert residual_prime(p)
    for w in range(1, 10):
        N = 4*p*w + 1
        q = next((q for q in range(3, isqrt(N)+1, 4)
                  if N % q == 0 and (q+1)**2 % (16*w) == 0), None)
        if q:
            print(p, first_ii(p), w, (q+1)//4, (N//q+1)//4)
            break
```

The December 12 arXiv and GitHub refresh returned [Dahan's quadratic factorization](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L259) and [Hughes's fixed-shift involution](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) at the same revisions. Their parameters differ from the squarefree coefficient rank. None of the example counts is a Lean theorem.
