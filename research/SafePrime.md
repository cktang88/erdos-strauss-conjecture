# Safe primes in the norm divisor test

Use the [norm criterion](../ESC/NormDivisor.lean) at $d=q,u=1$ and the hypotheses of the [safe-prime argument](reviews/NormDivisor.md). Thus $q=2h+1\ge11$ with $q,h$ prime, $p>4q$ prime, $p\equiv1\bmod4$ and $(q/p)=-1$. Set $N=p^2+4q$, $T=-p\bmod4q$. The general subgroup discussion is on paper with Python checks. [NormParity](NormParity.md) now proves the prime parity criterion. The [exception table](ExceptionLists.md) and [specialization at 11](../ESC/ElevenBranch.lean) are proved in Lean, the latter under Core and $J(11,p)=-1$. The [factor transfers](ElevenRescue.md) keep track of actual prime factors that the table discards.

**Subgroup membership always holds.** The target $T$ and all prime factors of $N$ lie in the subgroup $G$ of units modulo $4q$ whose reductions modulo $q$ are squares, by the reciprocity argument in the review. This subgroup has order $2h$. The factor $3\mid N$ has order $h$ modulo $q$ and order 2 modulo 4. Thus $3$ alone generates $G$. The outstanding constraint is the available multiplicity of each factor.

## Exact exceptions for 11

Additionally restrict $p$ to the six Mordell classes and exclude the early fixed test at offset 11. For $q=11$, $T$ is one of $3,15,23,27,31$ modulo 44. The first three values would give $T\equiv4r\bmod11$ with $r=9,1,3$ respectively. Here $3\mid x=(p+11)/4$ since $p\equiv1\bmod3$, so $r\mid x^2$ and $11\mid x+r$, contrary to the exclusion.

Since $p^2\equiv1\bmod15$, put $R=N/15$. The divisors $3,15$ of $N$ and their complements give four distinct classes, all the classes above except $T$, for either remaining $T$. Thus finding $T$ is equivalent to filling the whole $3\bmod4$ part of $G$.

List the prime factors of $R$ modulo 44 **with multiplicity**, discarding copies of 1. A match fails exactly for the following multisets up to permutation.

| $T$ | Exceptional lists |
|---|---|
| 27 | $(31)$, $(3,25)$, $(5,15)$, $(3,5,5)$, $(3,15,31)$, $(15,15,15)$, $(3,5,15,15)$, $(3,15,15,15,15)$ |
| 31 | $(3,37)$, $(9,27)$, $(3,3,27)$, $(3,9,9)$, $(3,3,3,9)$, $(3,3,3,3,3)$, or any odd number of copies of 23 alone |

Indeed every divisor of $N$ is a divisor of 15 times a divisor of $R$, even if they share factors. Consequently no subproduct of the list may belong to $F=\{T/d\bmod44:d\mid15\}$ on failure. The five possible entries in $G\setminus(F\cup\{1\})$ are $3,5,15,25,31$ for $T=27$, and $3,9,23,27,37$ for $T=31$. The routine `classify` in [safe_prime.py](../scripts/safe_prime.py) checks every multiset of lengths 1 through 5 over each alphabet for this avoidance and total product $T^2/15\bmod44$. The empty list has the wrong total. Among all length-six multisets, **without** restricting their total, only six copies of 23 for $T=31$ avoid $F$. Any longer avoiding list has every six-element sublist of this form, so consists solely of 23. Since $23^2\equiv1\bmod44$ and the required total for $T=31$ is 23, precisely the odd lengths work.

For example $p=2521$ gives $T=31$, $N=3^2\cdot5\cdot141233$, and list $(3,37)$. No divisor hits 31 even though the generated group contains it. Type II works at index 6 with fixed divisor 8.

## Stronger sufficient bounds for general safe primes

Count prime factors different from 1 modulo $q$ with multiplicity, $E$ of class 1 and $O$ of class 3 modulo 4. As in the review, a score $b$ gives at least $\min(h,1+b)$ classes of divisors congruent to 3 modulo 4. Hence $b\ge h-1$ forces a match. The basic score is $E+\lfloor(O-1)/2\rfloor$.

* If some discarded factor is 3 modulo 4, use it to correct the parity of every product without changing its residue modulo $q$. All $E+O$ factors now give free binary choices, so the parity score is $E+O$.
* Otherwise $O$ is even, since $N\equiv1\bmod4$. Pair the $O$ factors. Each pair $r,s$ offers either two even selections $1,rs$ if $rs\ne1\bmod q$, or two odd selections $r,s$ if $r\ne s\bmod q$. At least one option is available since the square subgroup modulo $q$ has odd order. If any entry is outside $\{3,3^{-1}\}\bmod q$, pair that entry with 3 to allow either parity, choosing this pair last to force odd total parity. If all entries lie in this set and the inverse count is odd, any pairing has an odd number of mixed pairs, which give odd selections, and equal pairs give even selections. In either case the parity score is $E+O/2$. Otherwise retain the basic score. The $E$ factors are free in all these cases.
* Among $n$ free factors group residues modulo $q$ up to inversion and let $L$ be the largest group size (zero for no factors). Form $\min(\lfloor n/2\rfloor,n-L)$ disjoint pairs across different groups. If one group has a majority, pair each outsider with it. Otherwise sort by group and pair positions $i$ and $i+\lceil n/2\rceil$ for $1\le i\le\lfloor n/2\rfloor$. Each pair gives four distinct products $1,r,s,rs$. By [Cauchy–Davenport](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/CauchyDavenport.lean) in the order-$h$ square subgroup this adds three to the score in place of two. The paired score adds the number of these pairs to the parity score.

## Finite check

Run `python3 scripts/safe_prime.py` with SymPy (tested with 1.14.0). It uses the same 1,732 primes below $10^7$ as [large_g.py](../scripts/large_g.py), independently enumerates actual divisors, and checks the decoded equation on each hit. Full means all $h$ classes congruent to 3 modulo 4. Match means some divisor equals $T$ modulo $4q$ with no size cutoff. Each score column counts instances reaching $h-1$.

| $q$ | Eligible | Basic | Parity | Paired | Full | Match |
|---|---:|---:|---:|---:|---:|---:|
| 11 | 185 | 24 | 79 | 105 | 117 | 117 |
| 23 | 853 | 0 | 0 | 0 | 46 | 179 |
| 47 | 868 | 0 | 0 | 0 | 5 | 98 |
| 59 | 860 | 0 | 0 | 0 | 10 | 99 |
| 83 | 891 | 0 | 0 | 0 | 6 | 114 |
| 107 | 888 | 0 | 0 | 0 | 0 | 61 |
| Pairs | 4,545 | 24 | 79 | 105 | 184 | 668 |
| Distinct inputs | 1,690 | 24 | 79 | 105 | 177 | 592 |

At $q=11$ the pure 23 case accounts for 13 of 68 misses. Across all six tests 42 inputs lack an eligible $q$ and 1,098 have eligible primes but no match. Among these 1,140 inputs the first Type II rescue was fixed only for 631, dual only for 44 and both for 465. Index 5 accounted for 545 and index 6 for 359. The latest was index 27 at $p=8803369$ with fixed divisor 121.

The bounded lists isolate a remaining problem for $q=11$. The factors $1\bmod44$ are unrestricted, and the pure 23 family is unbounded too. A useful next test is to force a different modulus or Type II on these exceptional factorizations. Beyond 11, most actual matches occur before full coverage, so a target-specific test deserves priority over stronger full-coverage estimates.
