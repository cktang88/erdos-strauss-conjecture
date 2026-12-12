# Independent review of the four combined misses

December 12, 2026 UTC. [Search](../../scripts/blind.cpp), SHA-256 prefix `b679af46f3e2` · [Report](../Blind.md), `be5585696698`

**The four examples check out.** They refute coverage by the specified exact and two remainder searches. Every example has a Type II witness at $(u,a)=(2,1)$, so none satisfies a global failure hypothesis for Type II. The $10^{12}$ search adds tests and is confined to $289,529\pmod{840}$. These are numerical results outside Lean.

## Independent checks

I tested primality with SymPy and checked both fixed residues on all divisors of $(M+j)^2$ at $j=1,2,3,4$ and every $j\mid M$. For exact indices I also enumerated divisors of $j^2$, $p+4j-1$ and $(4j-1)p+1$ directly. For each distinct reduced remainder pair I factored $ap+u$ with SymPy, starting a list at $[1]$ and multiplying by every exponent of each odd prime modulo $4ua$. The resulting lists contain neither target residue. I retained multiplicity for counts and reused the list length when the same pair recurred.

| $p$ | Distinct lower pairs | Distinct upper pairs | Distinct across both | Odd divisors, lower | Odd divisors, upper |
|---:|---:|---:|---:|---:|---:|
| 729242089 | 13,479 | 13,476 | 26,921 | 574,256 | 577,078 |
| 1232993689 | 17,518 | 17,526 | 34,995 | 791,654 | 782,232 |
| 1642843129 | 20,229 | 20,231 | 40,412 | 918,794 | 933,950 |
| 2494340809 | 24,927 | 24,929 | 49,805 | 1,174,902 | 1,177,806 |

I also checked the omission at the last prime. The eight divisors of $(13p+7)/4=89\cdot131\cdot695309$ give $4j\bmod 13\in\{3,4,5,7\}$. This rules out either sign at every index **for that pair**. Scaling a pair by $c<p$ cannot improve it because $s\equiv-1$ or $-p\pmod c$ implies $\gcd(s,c)=1$.

## Why the speedups preserve the search

* Each class is coprime to 840. For a prime $q>7$, the inverse of 840 modulo $q$ gives a single residue of the index for each affine form. The primality strike skips $p=q$. At offsets 3 and 7 the shifted denominators are nonzero squares modulo the respective offset. Any nonsquare prime factor above the square root requires another nonsquare factor below it. The classes exclude 2 and 5 as factors of $M+1$ and 3 and 5 as factors of $M+2$. These are all possible forbidden primes at most 7.
* The [exact test reductions](Complementary.md) apply only where $j\mid M$. Products of divisors of two factors cover all divisors of their product even if a prime divides both factors. Removing powers of 2 preserves both odd target classes. In the verifier $\gcd(j,f)$ is the odd part of $j$ because $4j\mid ap+u$ and $f$ is its odd part.
* For the extra strikes, $p\equiv1\pmod{24}$ makes the targets coincide for $ua\mid6$. Factors $-1$ at the relevant modulus work directly. The complementary cases follow from $5\cdot7\equiv3\pmod8$, $17\cdot23\equiv7\pmod{24}$ and $19\cdot23\equiv5\pmod{24}$. If $q\equiv14\pmod{15}$ divides $p+15=4x$, then $xq\mid x^2$ gives $15\mid x+xq$. These preliminary exclusions need only be sufficient because the remaining inputs receive all tests.
* The largest remainder coefficient is at most $2{,}000{,}001$ for $p<10^{12}$. Thus $ap+u$ fits in 64 bits. Its split factor $b=(ap+u)/(4j)$ is at most $2p$ because $u<a\le4j+1$ and $j\ge2$. Every factored argument fits the prime table bound $6\,\mathrm{hi}+6$. An exact product near $p^2$ can exceed 64 bits. The scan uses 128-bit products for those divisor tests and for the large square case.

I rebuilt with GCC and reran all four verifier calls and the ordinary scan. It returned 449,107 selected primes, 969 exact misses and the four combined misses. Rerunning strong mode gave 4,773 survivors and 83 exact misses below $10^{11}$, then 20,411 and 258 in $[10^{11},10^{12})$. Both runs gave zero combined misses. Disabling all optional early strikes in strong mode preserved the output below $10^9$ with 180 survivors and five exact misses. For both modes I compared selected primes to direct primality and divisor tests on $[0,5000001)$, $[729242089,729242090)$, $[1231993689,1232993689)$ and $[999999000001,10^{12})$. All eight sets agreed.

## External comparison

I refreshed the arXiv and GitHub searches before reviewing. The [fixed-shift Lean proofs](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean) include `shift3_fail_iff` and `shift7_fail_iff_of_mod24`, precisely the two early factor restrictions. [Dahan's paper](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex) and the [hot corridor notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) concern other families. I used the local definitions to check the combined claim.
