# From prime factors of the norm to Type II

[Lean proofs](../ESC/ElevenRescue.lean) · [Reproducible checks](../scripts/eleven_rescue.py) · [Exceptional lists](SafePrime.md)

**A prime factor invisible modulo 44 can force Type II.** Let $p$ be a Mordell prime, $p\equiv1\pmod5$, $N=p^2+44$ and $T=-p\bmod44$. Under $T=27$, every occurrence of the prime **89** in $N$ forces a solution. In particular it is unsafe to forget the actual factors $1\bmod44$ when switching branches.

## Checked mechanism

For a general norm divisor $\ell\mid p^2+n$ and a reciprocal mark $\ell\mid pt+1$, the fixed mark satisfies
$$
\ell\mid p+x\quad\Longleftrightarrow\quad \ell\mid x+nt.
$$
Indeed $p+x+(p^2+n)t=x+nt+p(pt+1)$. This is `marks`, valid even for composite divisors. For the [two affine forms](DistinctRows.md), a common mark at the same offset would require $\ell\mid n+1$ since $t$ is invertible. For $n=44$ this rules out a collision at every prime except 3 and 5, both positive at these inputs. Instead take $x=4r$ as a congruence for a dual test. For $h>0$, $r\mid h^2$, $4h-1=m\ell$, $(m,\ell)=1$, the two conditions $m\mid p+4r$ and $\ell\mid 4r+nt$ suffice by `lift_mark`.

The stronger test `two_roots` uses a prime $\ell$ and two choices $r,s\mid h^2$ with
$$
\ell\mid r+s,\qquad 16rs\equiv n\pmod\ell,\qquad m\mid p+4r,\qquad m\mid p+4s.
$$
Then $(p+4r)(p+4s)\equiv p^2+n\equiv0\pmod\ell$. Either root supplies a dual witness modulo the full $m\ell$. For $p$ prime, $p\equiv1\pmod{12}$, [Transfer](../ESC/Transfer.lean) turns this into a Type II hit at **some** index $i$ with $12i^2\le p-1$. We do not assume that $h$ itself satisfies this bound.

| Actual prime dividing $N$ | Additional condition given $p\equiv1\pmod5$ | $m$ | $h$ | $r,s$ |
|---|---|---:|---:|---:|
| 89 | $p\equiv6\pmod{11}$ | 55 | 1224 | 81, 93636 |
| 37 | $p\equiv2\pmod7$ | 35 | 324 | 486, 17496 |

These are `neutral89` and `label37`. The other three Lean tests retain the root orientation. At $p\equiv35\pmod{47}$ take dual $(h,r)=(12,3)$. At $p\equiv582\pmod{683}$ take $(854,196)$ using $5\cdot683\mid p+784$. At $p\equiv5\pmod{23}$ and $p\equiv4\pmod{27}$ take fixed $(6,729)$ since $27\mid(p+23)/4$. The last two primes are both $23\bmod44$. Lean 4.36 reported only standard axioms for all nine public theorems.

## Failure through 23 occurs for every family

Run `python3 scripts/eleven_rescue.py` with SymPy. Among Mordell primes below $10^9$ surviving the [four filters](../scripts/safe_prime.py) with $J(11,p)=-1$, all 6,693 had $p\equiv1\pmod5$. For speed the script starts with $T=27,31$ by the earlier exclusion. It presieves by the necessary prime classes at offsets [3, 7, 11](../ESC/Mordell.lean) and [15](../ESC/Fifteen.lean). Since $p$ itself uses one exceptional factor at 11, [the factor theorem](../ESC/Eleven.lean) forces $(p+11)/12$ to have only factors $1\bmod11$ except one of class $p\bmod11$. This excludes $p\equiv7\pmod9$. The early tests are then rerun exactly. Divisor supports are built from the factors of $N/15$ with multiplicity.

Of 2,182 norm misses, 932 missed Type II at index 5, 733 at 6 and 341 at both. Here $p\equiv1\pmod{120}$, so $5,6\mid M=(p-1)/4$. By `fixed_same`, whenever $h\mid M$ the fixed test includes every dual witness at the same $h$. This explains why no dual-only rescues occur at these two indices. The table gives the least observed prime missing both indices in each list and the first successful index. The starred row comes from a separate targeted search for a factor 3 and two small primes $15\bmod44$, outside the survey bound.

| $T$ | List | Misses of norm | Also fail 19 and 23 | Example $p$ | First index |
|---|---|---:|---:|---:|---:|
| 27 | 31 | 295 | 44 | 696361 | 7 |
| 27 | 3,25 | 315 | 44 | 270001 | 7 |
| 27 | 5,15 | 158 | 27 | 7543201 | 7 |
| 27 | 3,5,5 | 136 | 28 | 17587081 | 7 |
| 27 | 3,15,31 | 131 | 21 | 2062561 | 10 |
| 27 | 15,15,15 | 7 | 2 | 105145321 | 7 |
| 27 | 3,5,15,15 | 27 | 8 | 140394601 | 8 |
| 27 | 3,15,15,15,15 | 0 | 0 | 138571025401* | 7 |
| 31 | 3,37 | 353 | 56 | 196561 | 7 |
| 31 | 9,27 | 122 | 14 | 24386881 | 7 |
| 31 | 3,3,27 | 145 | 22 | 44576281 | 8 |
| 31 | 3,9,9 | 44 | 9 | 9328321 | 8 |
| 31 | 3,3,3,9 | 58 | 9 | 76771081 | 8 |
| 31 | 3,3,3,3,3 | 28 | 4 | 2315161 | 12 |
| 31 | pure 23 | 363 | 53 | 464521 | 7 |

At the starred prime $N/15=3\cdot499\cdot8287\cdot328651\cdot313978207$. The first fixed divisor is 4961. None of the examples asserts failure of the complete Type II search. At 2521 the first hit remains fixed $r=8$ at 6. At 8803369 the first hit is fixed $r=121$ at 27, but $T=19$ places it outside this branch.

| First successful index | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Inputs | 1250 | 591 | 151 | 149 | 12 | 16 | 4 | 3 | 3 | 1 | 2 |

There were 1,343 first hits by fixed alone, 3 by dual alone and 836 by both. The five label lemmas apply to 73 distinct misses, respectively 27, 7, 29, 1 and 9 in the order described above. The 363 pure cases split into 351 of length one and 12 of length three. There were 568 misses with neutral factors, 56 with at least two and none repeating a single neutral prime.

The script independently checks larger controls. At $45354542521$, $T=31$, $89^2\mid N$, the list is three copies of 23 and the first hit is at 8. At $51781008241$, $T=27$, $89^2\mid N$, the list is $(3,5,5)$ and the first hit is at 7. The neutral lemma gives another witness there. A pure triple without any neutral factor at $29132612401$ first hits at 7. At $41349956881$ the pure list has length five and first hits at 6.

## Scope and sources

The script searched all primes $11<\ell<5000$ with $m\mid165$ for a single modulus whose two roots are covered using only $p\equiv1\pmod{15}$ and $p\bmod11\in\{2,6\}$. Only $(89,55,6)$ worked. Including $p\bmod7$ allowed the second lemma. The [subsequent Lean bound and independent computation](RootLimit.md) remove the limit of 5000 for this common-modulus test. A next test should use more than one modulus per label or a variable cofactor. Fixed small label tests leave most inputs uncovered.

I refreshed [Dahan's common-factor obstruction](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3239-L3255), [Pasky's z92 notes](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/STATUS.md), the [AI research archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) and [finite notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). [Adeel's revision](https://github.com/Adeel-19U/erdos-straus-lean/commit/62c6a467e2c50da86b65e09d205042ab1ec75b9b) consolidated the positive-parameter tables. The arXiv update query still returned [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) first, and the [OpenAI release](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) was unchanged. I found no external theorem implying universal coverage. These are source checks only.
