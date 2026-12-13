# Independent review of the safe-prime norm test

**Pass.** I ran [safe_prime.py](../../scripts/safe_prime.py) at SHA-256 prefix 89dad63e4971 and independently checked [the note](../SafePrime.md) at af039766692d. The classification and score deductions are on paper. The numerical tests concern the specified finite cohort.

## Group and target

Under the hypotheses $q=2h+1\ge11$ with $q,h$ prime, $p>4q$ prime, $p\equiv1\bmod4$ and $(q/p)=-1$, we have $q\equiv11\bmod12$. Thus $3\mid N=p^2+4q$. For each prime $r\mid N$, $r\nmid 2pq$ and $(r/q)=(-q/r)=1$. Also $(-p/q)=1$. In the square group modulo $q$, 3 is nonidentity and so has order $h$. Its order modulo 4 is 2. The generated group modulo $4q$ is exactly the one claimed.

There is an **exact parity test** at every such $q$. Write $S$ for the set of distinct divisor residues congruent to 3 modulo 4. Complementation preserves $S$ and acts by $z\mapsto T^2/z$, since $N\equiv T^2\bmod4q$. At a fixed residue $z$, the quotient $z/T$ is 1 modulo 4 and a square modulo $q$ of order dividing 2. Oddness of $h$ forces $z/T=1$ modulo $q$. Thus $T$ is the only possible fixed residue and
$$
T\in S\quad\Longleftrightarrow\quad |S|\text{ is odd}.
$$
This uses distinct residues. Counting divisors with multiplicity would give even cardinality even on a hit, since $p^2<N<(p+1)^2$. The parity identity alone supplies no lower bound on hits.

## Exact table at 11

The early fixed test at 11 excludes $T=3,15,23$ using $r=9,1,3$ respectively. With $T=27,31$, the residues of $3,15,N/3,N/15$ are respectively $(3,15,23,31)$ and $(3,15,27,23)$ modulo 44. Hence any hit fills the five classes congruent to 3 modulo 4. The argument only uses the Mordell classes and the stated early exclusion in addition to the safe-prime hypotheses.

I independently enumerated **ordered** strings over all nine nonidentity group elements without the prefiltered alphabets. Start with support $\{1,3,5,15\}$ and total 1. On appending $r$, replace the support $A$ by $A\cup rA$, multiply the total by $r$ and discard if $T$ occurs. Before testing the total, counts of surviving strings at lengths 0 through 6 were

| Target | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 27 | 1 | 5 | 14 | 22 | 17 | 5 | 0 |
| 31 | 1 | 5 | 11 | 11 | 6 | 2 | 1 |

After requiring total $T^2/15$ and identifying permutations, I obtained exactly the two published lists. The sole length-six survivor before that requirement is six copies of 23, for $T=31$. No product of such copies can change the support beyond the first copy, and every longer avoiding string must have all entries 23. The total is 23 precisely for odd lengths. Entries $1\bmod44$ leave both support and total unchanged, including when repeated. This is a classification **conditional on the given norm factorization**. It does not assert prime inputs realizing every list or arbitrarily long lists.

## Parity, pairing and counts

With a discarded odd factor one copy suffices to correct parity for every product separately. Its reduction modulo $q$ is the identity. Without it, the number of retained odd factors is even. A pair outside the equal and inverse cases offers both parities, each with two distinct residues. If no such pair can be formed, every retained odd entry must be 3 or its inverse modulo $q$ because 3 is present. Mixed pairs force odd selections and equal pairs force even selections. The number of mixed pairs has the parity of the inverse count. If that fails to give odd total parity, the reserved-3 proof of the basic bound still applies.

For $n$ free factors the cross-group pairing count is bounded by both $\lfloor n/2\rfloor$ and $n-L$. The constructions attain the smaller bound, since in the balanced case no sorted group spans positions separated by $\lceil n/2\rceil$. Every resulting four-choice set uses distinct residues. The group of order $h$ permits the repeated Cauchy–Davenport step on disjoint occurrences, even for repeated prime factors.

I independently generated primes with SymPy, rebuilt the early filters using modular product sets from factorizations, and computed divisor supports by iterating $A\gets A\cup rA$ once per prime occurrence. I tested the parity score by recursively exploring all odd-factor pairings and allowed parities, and the paired score by maximizing disjoint cross-group pairs recursively. All six rows and distinct-input counts agree. I also checked the exact parity equivalence above on all 4,545 eligible pairs.

* Among 185 eligible inputs at 11, 117 hit. The 68 misses split as 31 at $T=27$ and 37 at $T=31$. Of the 13 pure-23 misses, 12 had length one and one had length three. Of all 68 misses, 21 had discarded factors congruent to 1 modulo 44, including seven pure-23 cases.
* The 1,732 inputs gave 592 distinct successes and 1,140 remaining inputs. I recomputed their first Type II witnesses independently. Fixed only, dual only and both counted 631, 44 and 465. Indices 5 and 6 counted 545 and 359. The maximum index was 27 at $p=8803369$ with fixed witness 121. For $p=2521$ the first rescue was fixed witness 8 at index 6.

A match here uses $d=q,u=1$ in [NormDivisor](../../ESC/NormDivisor.lean). A failure at one or even all six sampled primes leaves other multipliers and all $u>1$ available.
