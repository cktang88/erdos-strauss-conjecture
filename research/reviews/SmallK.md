# Independent review of the four reciprocal offsets

December 12, 2026 UTC. [SmallK.lean](../../ESC/SmallK.lean), SHA-256 prefix `fa37725c2124` · [Argument](../SmallK.md), `57760da685fb`.

**Confirmed.** All five public theorems compiled and used only `propext`, `Classical.choice` and `Quot.sound`. The residue restrictions are consequences of failures at the indicated indices. The local examples do not establish global failure of either branch.

## Checking the classification

A divisor $q$ of $K_t$ satisfies $pt\equiv-1\pmod{4q}$, hence $J(q,p)J(q,t)=1$. In particular both characters equal $1$ or both equal $-1$. For $K_t=bqw$ I enumerated all pairs $i,j$ modulo $t$ satisfying
$$4bij\equiv1\pmod t,\qquad -1\notin\{i,bi,j,bj\}\pmod t.$$
The possible $i$ were $\{1\}$ at 3, $\{1,2,4\}$ at 7, $\{1,2,3,4,5,6,9\}$ at 11 and $\{1,2,4,8\}$ at 15. Only 2 and 6 at 11 are negative. The use of $b=2$ at 15 gives $qw\equiv2$ there. A full-row prime omitted in passing to $K_t/b$ divides $b$ and cannot be negative by the small-character lemma.

At 11, removing one 3 gives $W\equiv1$. A class 2 factor rules out 4, 5 and 9 and a class 6 factor rules out 3, 5 and 9 by multiplication. Each negative class occurs at most twice. In the presence of 2, two copies of 3 are impossible because $2\cdot3^2\equiv7$. In the presence of 6, two copies of 4 give $6\cdot4^2\equiv8$. Thus if any negative class occurs, at most four nonidentity factors remain. Enumerating these multisets independently gives exactly the four listed in [SmallK](../SmallK.md).

For each repaired pair $a,b$ with $ab\mid K_{11}$ and $11\mid a+b$, the residue $ab\equiv-a^2$ is a nonsquare unit. Thus $J(ab,p)=-1$, and $d=K_{11}/(ab)$ is also negative because $4K_{11}\equiv1\pmod p$. [Extraction](../../ESC/Negative.lean) therefore gives a full reciprocal witness as well as the solution asserted by `repair_eleven`. The product bound matters when factors repeat. At $p\equiv4\pmod5$ the forced extra 5 eliminates both 2 and 6 in either stripped row by testing the divisor and its product with 5. This uses the two separate failure hypotheses for the two rows.

## Local comparisons

I checked primality, all factorizations and the three exclusions at each of $3,7,11,15$ in the four examples by enumerating divisors directly. The following pairs are chosen with $a b\mid K_{11}$. The last column is the first index for either [short Type II test](../Remaining.md).

| $p$ | One opposite pair at $K_{11}$ | First Type II index |
|---:|---|---:|
| 107881 | none | 5 |
| 1248241 | $(9,13)$ | 10 |
| 3735601 | $(59,381)$ | 6 |
| 134144641 | $(169,2559)$ | 5 |

**The two exceptional patterns can coexist.** At the prime $534601\equiv361\pmod{840}$,
$$
Y=13\cdot23\cdot149,\qquad W=523\cdot937.
$$
Both leave $\{2,6\}$ upon deleting the 1 residues. The two full divisor supports modulo 11 both equal $\{1,2,3,6,7\}$, with no opposites. All four fixed and reciprocal tests below fail at this prime. A later fixed Type II hit occurs at $x=133658$, since $14\mid x^2$ and $31\mid x+14$.

```python
from sympy import divisors, isprime

for p in (107881, 1248241, 3735601, 134144641, 534601):
    assert isprime(p) and p % 840 in (1, 121, 169, 289, 361, 529)
    for t in (3, 7, 11, 15):
        L = divisors((p+t)//4)
        K = (p*t+1)//4
        D = divisors(K)
        assert all((a+b) % t for a in L for b in L)
        assert all((4*a+1) % t for a in L)
        assert all((a+1) % t for a in D)
        pairs = [(a,b) for a in D for b in D
                 if a <= b and K % (a*b) == 0 and (a+b) % t == 0]
        if p == 534601:
            assert not pairs
        if t == 11:
            print(p, pairs)
```

I refreshed the arXiv, GitHub, Lean and notebook searches and checked [Pasky's paired shifts](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/PAIRED_SHIFT_EXTRACTION.md), [Dahan's factor identities](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex) and the local [fixed-row classification](../Mordell.md). The coexistence example checks a restriction at these offsets only.
