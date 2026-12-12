# Independent review of the complementary divisor search

**December 12, 2026 UTC.** I reproduced the [search](../../scripts/factor_pairs.py) and its regression checks. Two of the proposed tests follow from the fixed-denominator test. The combined family fails at the solvable prime $16267729$. This is a finite computational obstruction to a restricted search.

## Which tests add coverage?

Write $p=4M+1$, $jk=M$, $q=4j-1$ and $x=M+j=j(k+1)$. Then $p+q=4x$ and $qp+1=4j(p-k)$. The candidate divisors $s$ of the two linear forms have $s\equiv-1$ or $-p\pmod{4q}$, so are odd. Removing the factor 4 is exact. Every divisor of $j(p-k)$ splits into a product of divisors of $j$ and $p-k$ by distributing prime exponents. Shared prime factors can duplicate candidates without changing existence.

1. Every dual hit $d\mid j^2$, $q\mid p+4d$ already gives a fixed hit. Indeed $j^2\mid x^2$ and $p+4d\equiv4(x+d)\pmod q$, with $q$ odd. This containment uses $j\mid M$.
2. If $s\mid p+q$ passes a linear test then $s\mid x$. The residues of $s$ and either $1$ or $p$ are opposite modulo $q$, so the [opposite-residue criterion](../Saturation.md) gives a completion at $x$. Here $p/4<x<p$ implies reducedness. Equivalently, the first case gives $q\mid x+x/s$ and the second gives $q\mid 4(x/s)+1$ by cancellation.
3. Consequently it suffices to test completion at $x$ and the linear form $qp+1$. This simplification preserves the misses. For any added product $m=ua\mid M$, one has $p\equiv1\pmod{4m}$. The two linear conditions on a divisor of $ap+u$ then coincide. In particular the extra products dividing 6 require only one residue test because $p\equiv1\pmod{24}$.

## Independent count

I sieved primes $p\equiv1\pmod4$ below $10^8$ in C++ without a precomputed list of classes modulo 840. For each $t=3,7,11,15$, I built the residues of divisors of $p(p+t)/4$ using prime factors with multiplicity and removed inputs with any opposite pair. All survivors lay in the six classes. I then used SymPy to enumerate $j\mid M$, check the fixed test via divisor residues, check the dual test via $q\mid4pw+1$, $w\mid j^2$, and factor $p+q$ and $qp+1$ **directly**. A second pass using just the two sufficient tests above agreed.

| Exclusive bound | Survive the first four offsets | Miss the joined search | Also miss all products dividing 6 |
|---:|---:|---:|---:|
| $10^7$ | 1,732 | 7 | 0 |
| $10^8$ | 11,250 | 42 | 1 |

The first successful extra triples $(u,a,s)$ in the script's ordering agree for all 42 misses, counting one empty result. The seven below $10^7$ are

| $p$ | $(u,a,s)$ |
|---:|---:|
| 878089 | $(2,1,87)$ |
| 1511449 | $(1,1,19)$ |
| 2392009 | $(1,2,223)$ |
| 5478169 | $(1,2,751)$ |
| 6294649 | $(1,1,67)$ |
| 6316249 | $(1,1,31)$ |
| 9711529 | $(1,6,2735)$ |

## The surviving input

At $p=16267729$, $M=4066932=2^2\cdot3\cdot227\cdot1493$. I independently factored each $ap+u$ by trial division and generated its divisors from prime powers. The 24 choices $m\mid M$ yield 162 ordered positive pairs with $ua=m$, of which 135 are coprime. Counting divisors once per pair gives 2,888 tests in total, 1,876 for the coprime pairs. All fail.

Even allowing arbitrary products $m=1,\dots,7$, no linear hit exists. At $m=8\nmid M$ both orientations succeed. The checks are $8p+1=303\cdot429511$, $303+p=32\cdot508376$, $p+8=543\cdot29959$, and $543+1=32\cdot17$. The fixed Type II test at $j=5$ also works with $x=4066937$, $58457\mid x^2$ and $x+58457=19\cdot217126$. The dual test at $h=18$ works with $r=1$ since $p+4=71\cdot229123$. Neither 5 nor 18 divides $M$. These tests therefore disprove no universal assertion about the unrestricted equation.

## Sources

[Dahan, proof of Theorem 2.1 at 4f95205](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) gives related dual Type II tests. [Pasky's joint factorization note at 47629cb](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md) compares products of different forms. Neither establishes completeness after restricting $j$ or $ua$ to divisors of $M$. I checked the initial script at SHA-256 prefix `e5ab0e270397` and the regression version at `426ab6a82e81`. The numerical checks are outside Lean.
