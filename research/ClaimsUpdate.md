# A test of López's congruences and a source update

December 12, 2026 (UTC). [Local Lean proofs](../ESC/ClaimTest.lean) · [Earlier review](Literature.md) · [Open implication](Remaining.md)

## What a hit would give

[López, arXiv:2404.01508v3, Conjecture 1, pp. 8–9](https://arxiv.org/pdf/2404.01508v3#page=8) asks whether every prime $p$ has positive $d,n$ satisfying

$$4dn-1\mid p+4d\qquad\text{or}\qquad 4dn-1\mid p+n.$$

An [AI-assisted audit, September 23](https://github.com/chokmah-me/fragile-proof-audit/blob/99267a4acb72d89718fffeb6246dc2e3f708f036/docs/audits/erdos-straus-gate.md) reports success for all 273 primes below $10^5$ in the six Mordell classes. We work directly with the displayed congruences, independently of the audit's search bounds.

For $p=4M+1$, `lopez_iff_comparable` proves the exact equivalent

$$\exists i,r>0,\qquad r\mid i^2,\quad 4i-1\mid p+4r,\quad (r\mid i\text{ or }i\mid r).$$

Take $i=dn$. The first congruence uses $r=d$, the second $r=in$ since $4in\equiv n\pmod{4i-1}$. Conversely, $r\mid i$ gives $d=r,n=i/r$. If $i\mid r$, then $n=r/i$ divides $i$ by cancellation, so take $d=i/n$.

At primes with $3\mid M$, `Lopez.quickII` transfers even an unbounded López hit to `QuickII M` by [changing indices](Transfer.md). Thus the failure hypothesis in `Missing` excludes **both** López families for every positive parameter pair. Proving their coverage would eliminate the hypothesis entirely.

### Why the short cutoff cannot be copied

At the residual prime $2521=4\cdot630+1$, the common cutoff is $\lfloor\sqrt{630/3}\rfloor=14$. The dual row works at $i=12,r=16$ since $16\mid144$ and $2521+64=47\cdot55$. Neither 12 nor 16 divides the other. The first López product is **22**. The pair $(d,n)=(11,2)$ gives $2521+2=87\cdot29$, and `lopez_cutoff_2521` excludes all positive pairs with $dn<22$ by a kernel check. This rules out a proposed shortening. López's conjecture allows larger products.

### A uniform repair of the interval argument

The [proof of Theorem 10, pp. 17–18](https://arxiv.org/pdf/2404.01508v3#page=17) uses $M=N!-j$ and divisors $N,N-1$ of $M+j$. As the audit observes, $4j-1$ need not divide $2N-1$ throughout $1\le j\le\lfloor N/2\rfloor$. For instance, $N=6,j=2$ gives $7\nmid11$.

Choose **$2j,2j-1$** instead. Both divide $N!$, they are coprime, and their sum is $4j-1$. More generally, whenever both divide $M+j$, write $M+j=w(2j)(2j-1)$. Then

$$4M+1+2j=(4w(2j)-1)(2j-1).$$

This gives the second López congruence with $d=w,n=2j$ even for composite inputs. See `lopez_of_pair` and `lopez_factorial_interval`. At $M=718$ the pair of divisors is $4,3$ and $w=60$. The construction requires divisibility of a chosen $M+j$, so it leaves the universal problem open.

## Source checks

* [Formal Conjectures #3952](https://github.com/google-deepmind/formal-conjectures/issues/3952) closed September 7 after the problem was represented. [The target](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean) is still marked open. The September 11 [Suro-One head](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L754) retains the assumption identified in the [earlier source audit](reviews/Claims.md). The [latest-version endpoint](https://zenodo.org/api/records/24889961/versions/latest) still returned [Balaji's December 6 record](https://doi.org/10.5281/zenodo.24889961). The admissible-key gap remains.
* [Adeel-19U's new eighth statement](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/Challenge.lean#L158) at the December 12 revision uses modulus $892371480$. Its square-of-unit exclusion alone leaves $p\equiv1$ modulo that modulus outside the theorem. [Hughes's December 9 Type II bound](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/RankinAndMain.lean#L968) gives a constant depending on the finite shift set. The [lower bound](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/ConditionalEHLower.lean#L1815) explicitly takes two sieve hypotheses. Neither supplies a pointwise hit.
* The August 24 [Kaggle notebook](https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/erdos_kaggle_scale_prover.ipynb) sets a $10^9$ limit and a fallback loop of 200 indices. Its [Colab companion](https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/erdos_colab_llm_verifier.ipynb) checks triples from at most the last 100 records. The same repository's [open Lean goals](https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/ErdosStraus/Targets.lean#L66-L78) include `one_mod_840` with only $n>0$. This fails at $n=1$, since three positive unit fractions sum to at most three. Its [main statement](https://github.com/GUINEA-PIG-TRENCH/erdos-straus-solver/blob/5047aa32be82ef798c5daf5ab2330ead794f7b81/ErdosStraus/Basic.lean#L17) correctly requires $n\ge2$.
* In arXiv searches for the name variants and Straus in math.NT, [Trybushnyi v2, December 8](https://arxiv.org/abs/2611.14167v2) was the latest relevant update found. [Bebeshin's Theorem 1](https://doi.org/10.5281/zenodo.24618672) prescribes failures at selected **shifts** $s$ with $(s/p)=-1$. The common-factor variable $d$ in `SquarefreeHit` is a different nonresidue. The theorem does not exclude any given rank of $d$ across all shifts.

The review used GitHub histories, source files and notebooks, arXiv, OpenAlex, DataCite and Zenodo. The direct Erdős Problems page returned HTTP 403. The scan is selective. External files were inspected as source only. Local Lean 4.36.0 checks of the equivalence, transfer, factorial interval and 2521 example reported only `propext`, `Classical.choice` and `Quot.sound`.
