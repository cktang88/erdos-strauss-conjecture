# Changing one denominator between prime inputs

[Lean proof](../ESC/Lift.lean) · [Character arguments](Character.md) · [Open target](Pointwise.md)

A hypothetical least counterexample $p$ would be prime. Every smaller prime $q$ would then have a solution. Can one choose any such solution, retain two of its unit fractions, and change the third to solve $p$? **This operation cannot cover even the solvable prime 1201.** The obstruction applies to every possible source triple and every ordering of its denominators.

## Rigidity

Suppose $q<p$ are odd primes and
$$
\frac4q=\frac1x+\frac1y+\frac1z,\qquad
\frac4p=\frac1X+\frac1y+\frac1z
$$
with positive integer denominators. Put $g=p-q$. Then `ESC.Lift.rigid` gives

$$pq=4gx+1,\qquad X=pqx.$$

In particular the source denominator $x$ is prescribed by the two primes. Subtracting yields
$$
d=pq-4gx>0,\qquad dX=pqx,\qquad d(pq+4gX)=(pq)^2.
$$
The only divisors of $(pq)^2$ below $pq$ are $1,p,q,q^2$. The last forces $4x=q$, impossible.

For the other two exclusions use the following observation. If $s=4b-1$, $a$ is prime and $J(a,s)=1$, then $s/(ab)$ cannot equal $1/y+1/z$. Indeed every divisor $v$ of $b$ has $J(v,s)=1$ by [jacobi_of_neg_one](../ESC/SieveDepth.lean) since $4v\mid s+1$. Thus all divisors of $(ab)^2$ have symbol $+1$. But $sy-ab$ would be such a divisor with symbol $J(-ab,s)=-1$.

* If $d=p$, then $p\mid x$ by coprimality with $4g$. Write $x=ph$, so $q=4gh+1$. Now $4/q-1/x=s/(pqh)$ for $s=4qh-1$. Since $q^2=p+gs$ and $J(q,s)=1$, we have $J(p,s)=1$. Apply the observation with $a=p$, $b=qh$.
* If $d=q$, then $x=qh$, $p=4gh+1$, and $4/q-1/x=s/(qh)$ for $s=4h-1$. Here $q=1+gs$ gives $J(q,s)=1$. Apply the observation with $a=q$, $b=h$.

This leaves $d=1$. Conversely, when $pq=4gx+1$, any solution at $q$ containing $x$ works after replacing $x$ by $pqx$, by subtraction. The congruence alone does not ensure a solution containing $x$.

## Consequences for descent

* **Gap.** By `gap_constraint`, $p\equiv q\pmod4$ and $p^2-1=g(4x+p)$ with odd second factor. Thus $g$ contains the entire power of two dividing $p^2-1$. In particular for $p\equiv1\pmod4$, $v_2(g)=v_2(p-1)+1$.
* **Distance from zero.** If $p\equiv1\pmod4$, then $4x-q\ge3$. Since $q^2-1=g(4x-q)$, `source_bound` gives $q^2\ge3g+1$. Equality occurs at $q=1481$, $p=732601$, $x=371$, $X=402528352051$, $y=271428794$, $z=183274$. Lean checks both primes, both equations and equality in the bound.
* **Fixed gap limits fail.** For any $B,N$, [unbounded_sieve_parameters](../ESC/SieveDepth.lean) supplies a solvable prime $p>N$ with $p\equiv1\pmod{840 B!}$. If $1\le g\le B$, then $2g\mid p^2-1$, contradicting the odd quotient. This is `unbounded_gap`. The result excludes all smaller odd primes within the prescribed distance, without asserting that a prime exists in that interval.
* **No source at any distance.** For $p=1201$ a kernel check of $4(1201-q)\mid1201q-1$ for $1\le q<1201$ leaves only $1105=5\cdot221$ and $721=7\cdot103$. At $q=2$ the difference $4/2-4/1201$ exceeds 1. Yet $(306,15980,172727820)$ solves 1201. This is `isolated_1201`.

These results rule out a universal induction step that keeps two denominators from one smaller prime. They leave open steps using composite inputs, changing additional denominators, or exploiting extra restrictions specific to a least counterexample.

## Source checks, December 12, 2026 UTC

The arXiv and OpenAlex search covered descent, prime powers and fixed denominators. [Elsholtz and Tao, Proposition 1.6](https://arxiv.org/abs/1107.1010v6) use a character obstruction at odd squares. [Fixed-denominator completions](https://doi.org/10.5281/zenodo.24885065) concerns prescribed denominators for a single input. The [p4rakernel Lean lemma](https://github.com/umpolungfish/p4rakernel/commit/33fb1416194e93fe67b464fdcd59e1f9cfb7eca6) scales all denominators from a divisor. The [AI-assisted polynomial descent note](https://github.com/ConfusedDuckCollectibles/Research1/blob/e3e21b05a15d9c00e07af08e6cf9694978986016/discoveries/erdos-straus-polynomial-descent/README.md) concerns polynomial identities over a quotient ring. The [Tne-max notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) searches candidate offsets one input at a time. The local argument is independent of these computations. No priority claim is made.
