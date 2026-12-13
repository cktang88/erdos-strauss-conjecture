# Review of the separating sign at 8761

**Pass for the stated restriction.** I trial-divided $p=8761\equiv361\bmod840$ and the eleven listed primes. Enumerating squares of the nonzero residues gave first missing residue 17. I reran the [independent enumeration](AllColumns.md#independent-enumeration-and-stronger-minimum) at this prime, looping over all direct divisors and testing reciprocal offsets via $t\mid4da^2\pm1$. The resulting set of cells agreed with [the original generator](../../scripts/projective_span.py). There are 179 primitive cells across 128 offsets. Evaluating the completely multiplicative sign by successive divisions gave these counts.

| Row and orientation | Positive products | Negative products |
|---|---:|---:|
| Direct equal | 23 | 0 |
| Direct opposite | 8 | 2 |
| Reciprocal equal | 130 | 0 |
| Reciprocal opposite | 16 | 0 |

In fact it suffices to delete just **two primitive cells** to obstruct the target, leaving 177. These are the direct cells $(t,a,b)=(79,1,1105),(215,11,204)$. Each alone recovers $\nu(17)$ after adjoining the small primes, since $1105=5\cdot13\cdot17$ and $204=12\cdot17$. Thus both deletions are necessary for any such obstruction in the primitive array. For unreduced pairs one must delete the whole corresponding classes under gcd cancellation and swapping.

## Minimum size of a separator

The eleven negative primes in the proposed assignment are optimal in number, assuming all primes below 17 are free. Indeed a separator must be negative on 17 and positive on 73 by the direct equal cell $(583,1,584)$ with $584=8\cdot73$. The table shows retained reciprocal cells with remaining odd prime exponents **after dropping** 17, 73 and primes below 17. In every case 17 occurred to odd exponent, so each row requires an odd number of negative signs among the displayed primes.

| $t$ | $a$ | $b$ | Remaining primes |
|---:|---:|---:|---|
| 99 | 5 | 43367 | 2551 |
| 1459 | 1 | 8755 | 103 |
| 1799 | 15 | 131342 | 3863 |
| 4519 | 17 | 13540 | 677 |
| 10435 | 1043 | 21913 | 149, 1289 |
| 21315 | 73 | 639523 | 37619 |
| 26279 | 3 | 26282 | 773 |
| 332279 | 2176 | 334455 | 2027 |
| 383687 | 219 | 1918654 | 56431 |
| 531927 | 547 | 532474 | 547, 15661 |

The ten displayed sets are disjoint, forcing ten negative primes besides 17.

## Limitation

The separator differs from the true character. For example $677^{4380}\equiv1\bmod8761$, whereas the reciprocal opposite cell at 4519 forces its separating sign to be negative via $13540=20\cdot677$. Thus adjoining this one larger positive character value would break the obstruction. The prime also has a Type II hit at $i=3$, since $51\mid2193^2$ and $11\mid2193+51$. This example leaves the implication under full Type II failure open. The reciprocal hits themselves illustrate why generating the prescribed nonresidue is stronger than finding a solution.

The [separator script](../../scripts/neutral_span.py) at SHA-256 prefix `4e464d1bb5a9` also passed locally. Its ten retained columns containing 17 are precisely the table above. As an independent check on the alternative target, 19 is the second positive quadratic nonresidue. At $t=47$, $K=102942=301\cdot(9\cdot38)$, with $9+38=47$ and $9\cdot38=2\cdot19\cdot3^2$. Thus the free prime 2 permits the second target there.
