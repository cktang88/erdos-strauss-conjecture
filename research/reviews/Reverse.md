# Internal review of the two orientations at the first missing product

**December 12, 2026 UTC.** I found no gap in [Reverse.lean](../../ESC/Reverse.lean). I reran Lean 4.36.0 on source SHA-256 `59d8626c6409095c67b9d44ba9cdd245ce272be4d02976c334f049fd5f0766e9`. Axiom queries for `reverse_fixed`, `first_orientation`, `second_orientation` and `first_iff` each reported only `propext`, `Classical.choice` and `Quot.sound`. The equivalence concerns one product and one divisor at a time. It gives no existence assertion.

## Checking the reductions

Let $p=4M+1$, $q=4j-1$, $j\mid M$.

* In the $(q,1)$ orientation, $s\mid p+q=4(M+j)$ and $4q\mid s+p$ make $s$ odd, so $s\mid M+j$. Also $j\mid M+j$, hence $sj\mid(M+j)^2$ even when $s,j$ have a common factor. Since $4(M+j+sj)=s+p+q(s+1)$ and $q$ is odd, this yields the fixed-row hit $r=sj$. No primality assumption enters `reverse_fixed`. At $p=47161$, $M=11790$, $j=5$, $q=19$, $s=35$, the result gives $r=175$ and $11795+175=19\cdot630$. Direct enumeration of the divisors of $47180=2^2\cdot5\cdot7\cdot337$ gives no Type II divisor congruent to $-1$ modulo 76 at the original pair.
* In `first_orientation`, $0<j<q$ gives $j\mid M$ by the prefix hypothesis. Primality of $p$ forces $M>0$, so $j\le M$. The [transfer lemmas](../../ESC/Transfer.lean) convert this unrestricted fixed hit into a short hit. They may change the index.
* In the $(1,q)$ orientation, $M=jk$ and $qp+1=4jT$ with $T=1+qk$. Again $s$ is odd. Thus $s=et$ with $e\mid j$, $t\mid T$, even if $j,T$ share prime factors. If $t\equiv1\pmod q$, then $s\equiv e\equiv4ej\pmod q$. Since $q\mid p+s$ and $ej\mid j^2$, this gives a dual hit at $j$. The endpoints $1,T$ both have that residue. The argument excludes the residue in **every** such split under the failure hypothesis.
* In `first_iff`, if both positive factors $u,a$ of $q$ exceed 1 they are smaller than $q$ and both divide $M$. Their coprimality forces $q\mid M$, a contradiction. This step matters for composite $q$ such as prime powers. Conversely a retained split gives a hit at $(1,q)$ by multiplying $e\mid j$ and $t\mid T$. The theorem places no size restrictions on $s$ beyond its divisibilities. Extra bounds on $s$ can be imposed identically on the two sides.

## Independent computation

I ran [split_probe.py](../../scripts/split_probe.py) at its default exclusive limit $10^7$, revision SHA-256 `a571bca9241d624261db5bbb5423c9929f8bbddd2bbfe9a22b5b7d3b102c96ac`. A separate C++ enumeration used a prime sieve and started at $p\equiv1\pmod{24}$. It tested offsets $s=3,7,11,15$ by seeking opposite residues among divisors of $px$, $x=(p+s)/4$. These fractions are reduced on the tested primes. I checked the fixed Type II row using opposite divisor residues of $x$ alone and the dual row using all products of two divisors of its index. The largest first successful index was 27.

For the structured [split](../../ESC/Split.lean), I enumerated $L\mid M$, $a\mid L$ and set $D=L/a$, $u=D-a$. I retained positive coprime pairs with $22ua<p$ and $ua\nmid M$. I factored $ap+u$ directly, checking $19\le s<p$ and $4ua\mid p+s$ for each divisor $s$. For each $e\mid\gcd(s,D)$ I tested $t=s/e\mid T=(ap+u)/D$ and set $y=T/t$. Every resulting tuple satisfied $4ua\mid e+y$. This independent traversal and the repository script both counted 5,031 distinct $(p,u,a,s)$ and 5,861 tuples including the split choices.

| Classification per prime | Count | Least prime |
|---|---:|---:|
| No structured hit | 245 | 1201 |
| Only trivial splits | 203 | 2521 |
| Nontrivial splits exist and every such pair admits Type II | 343 | 47161 |
| A nontrivial split lacks Type II at its pair | 941 | 7561 |

Here a nontrivial split has $e,t,y>1$. The Type II test at the pair uses **any** divisor of $ap+u$ congruent to $-1\pmod{4ua}$. The numbers count primes, with the last row taking precedence whenever one such failure occurs.

For the first-product test I found the least $q$ with $q\nmid M$. Among the 1,732 primes, 330 had $q\equiv3\pmod4$. All 330 missed both Type II rows at $j=(q+1)/4$. I checked all coprime factorizations $ua=q$ by direct divisors of $ap+u$ and verified each surviving split against the exclusions in `second_orientation`. Every hit also satisfied $19\le s<p$ in this sample.

| $q$ | Hits | Misses with $T=1+q(M/j)$ prime | Misses with $T$ composite |
|---:|---:|---:|---:|
| 7 | 48 | 104 | 157 |
| 11 | 2 | 11 | 8 |
| Total | 50 | 115 | 165 |

The pair and split enumerations agree with the script, including its separate count for the least missing product. The two local misses suffice for the direct fixed and dual contradictions. **All 1,732 primes pass the full Type II search**, so none realizes the full failure hypothesis in the Lean equivalence. The sample also supplies no composite $q$ in the eligible group.

## Adjacent work

The live arXiv, OpenAlex and GitHub check included [Dahan's linear criteria](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex#L471-L555), [Hughes's fixed-shift branches](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean#L401-L535) and [Atlas Lean's divisor criteria](https://github.com/facebookresearch/atlas-lean/blob/37c6d69dd6b0e54edc9306f91e8055dfd261c3f7/MathlibExt/NumberTheory/ErdosStrausDivisorPatterns.lean). These give context for the distinction between a linear divisor and a fixed-denominator witness. I inspected their statements and used no external declarations in the local Lean check.
