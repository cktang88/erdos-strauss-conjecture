# Exact factor lists for the norm at 11

[ExceptionLists.lean](../ESC/ExceptionLists.lean) proves the finite classification in [SafePrime.md](SafePrime.md) for **arbitrary lists of prime factors**. Only the arithmetic input conditions depend on the norm. There is no bound on the number or size of the primes.

## Interface

Let `fs` be a list of primes with repetitions, $R$ its product and $T=27$ or $31$. Assume

* every entry reduces modulo 44 into $G=\{1,3,5,9,15,23,25,27,31,37\}$,
* $15R\equiv T^2\pmod{44}$.

The theorem `ESC.ExceptionLists.exact` says that no divisor of $15R$ is $T\bmod44$ if and only if `Exceptional T (normalize fs)`. The theorem `normalize_eq` identifies normalization with reduction modulo 44, deletion of all copies of 1, and ascending insertion sort. The eight lists at 27 and the six short lists plus all odd repetitions of 23 at 31 are written out in the public definitions `short27`, `short31` and `Exceptional`. The reverse implication `missing_of_exceptional` needs only primality of the entries.

For the intended application take $R=(p^2+44)/15$ when the division is exact, and $T=-p\bmod44$. A failure at these parameters only excludes this fixed norm test.

## How the finite check handles arbitrary length

The attainable residues start at $D=\{1,3,5,15\}$ and adjoining a prime $r$ updates $D$ to $D\cup rD$ modulo 44. In Lean, membership in this list is proved equivalent to divisibility with the specified residue using `Nat.dvd_mul` and `Nat.dvd_prime`. In particular, any common factors of $R$ and 15 are handled with their full multiplicities. Swapping adjacent entries preserves membership. Multiplying by $1\bmod44$ cannot add a residue.

On a miss every suffix must also miss. Induct on the list, keeping all normalized suffixes still possible before checking the total product. There are 24 listed states at 27 and 18 at 31, each count including the empty list. At 31 there is also an unbounded family of positive repetitions of 23. From each listed state Lean checks all nine nonidentity inputs. If a transition still misses, it lands in a listed state or enters the repetition family. Once in this family, the support contains the support of the singleton list $[23]$, so the next nonidentity input must equal 23 to keep missing. Conversely the singleton support is closed under multiplication by 23 and excludes 31.

Finally the total congruence filters the finite states and excludes even repetitions since $23^2\equiv1\bmod44$. The reverse implication checks the short lists directly and uses closure for repetitions. This induction replaces any need to assume that six entries suffice.

## Checks and scope

The module compiled with Lean 4.36.0. The finite transitions use `decide +kernel`. The axiom reports for `exact`, `missing_of_exceptional` and `normalize_eq` contain only `propext` and `Quot.sound`. Separate kernel examples confirmed that $[141233,3]$ normalizes to $[3,37]$ and that inserting the prime 89 among seven copies of 23 still gives an exception at 31.

The source refresh found [Adeel's consolidated small-parameter lists](https://github.com/Adeel-19U/erdos-straus-lean/blob/62c6a467e2c50da86b65e09d205042ab1ec75b9b/optimality/Xi5/SmallTau.lean) and [its Z-list criterion](https://github.com/Adeel-19U/erdos-straus-lean/blob/62c6a467e2c50da86b65e09d205042ab1ec75b9b/optimality/Xi5/NonSq.lean), which describe covering witnesses at different parameters. [Few small primes suffice to cover unit groups](https://arxiv.org/abs/2610.04678v1) allows selecting primes for almost all moduli. Here the prime multiset is prescribed by a single norm. Neither that result nor the analytic assumptions discussed in [OpenAI family 384](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/docs/384.md) are dependencies. The [finite verification notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) supplies no input to the certificate.
