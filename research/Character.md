# Prime factors at a prescribed denominator

[Character.lean](../ESC/Character.lean) and [Barriers.lean](../ESC/Barriers.lean) connect two uses of quadratic reciprocity. [Independent review](reviews/Character.md) includes examples that disprove the converses.

For a positive input $n$ and a prescribed denominator $x$, put $t=4x-n$. Suppose $n\equiv1\pmod4$, $t>0$, and $\gcd(n,t)=1$. Write $J(a,t)$ for the Jacobi symbol. If $x$ works, [two-term completion](Completion.md) gives $d\mid (nx)^2$ with $d\equiv-nx\pmod t$. Since $n\equiv4x\pmod t$, the number $nx$ is a nonzero square modulo $t$. Since $t\equiv3\pmod4$, this forces $J(d,t)=-1$. Some prime $q\mid nx$ has $J(q,t)=-1$.

When $n\equiv1\pmod8$ and $q\mid x$, the prime $q$ must be odd. Otherwise $t\equiv7\pmod8$ gives $J(2,t)=1$. For odd $q$, reciprocity gives $J(q,t)=J(-t,q)=J(n,q)$.

* **Prime input.** Let $n=p\equiv1\pmod8$ be prime and $0<x<p$. The coprimality is automatic. If the negative factor found above is $p$, the equality $J(p,t)=J(x,t)$ gives another negative factor in $x$. Thus some odd prime $q\mid x$ must be a nonresidue modulo $p$. This is `nonresidue_factor`. [Kastoris](https://doi.org/10.5281/zenodo.24695010) discusses a related condition on the common divisor of Type I triples. Our filter applies to either branch.
* **Square input.** Let $n=p^2$ for an odd prime $p$. If $p$ is coprime to $t$, no prime of $x$ can contribute the negative sign because $J(p^2,q)$ is a square. Therefore $J(p,t)=-1$. This recovers [Pyle, Lemma 2](https://doi.org/10.5281/zenodo.24637806) and the necessity in [Liu, Proposition 3](https://github.com/straysheep1228/erdos-straus-prime-squares). If $p\equiv1\pmod t$, the shift fails.

## One family defeating several restrictions

Fix any bound $B$ and any threshold $N$. [SieveDepth](TypeII.md) gives a solvable prime $p>N$ with $p\equiv1\pmod{840J!}$ for a selectable $J$. Set $J=\max(B,\operatorname{period}(B))$, using the progression from the [rectangle audit](Claims.md). Then every $1\le t\le B$ divides $840J!$, as does the rectangle period. Both $p$ and $p^2$ defeat that fixed search. The square also has **no** successful offset through $B$, even if the last two denominators are unrestricted. Meanwhile both inputs have strict solutions. The two parameter obstructions at $p$ from SieveDepth hold simultaneously. This is `simultaneous_barriers`.

The distinction matters. The square conclusion rules out every bounded offset on these examples. At the prime itself the rectangle restricts both variables. This does not prove unbounded first offsets for primes.

## Notebook audit

The GitHub search for `erdos-straus language:"Jupyter Notebook"` returned eight repositories. A related Egyptian-fractions query added two. Across these ten trees, 179 notebook paths collapsed to 27 distinct Git blobs, including unrelated material. Seven repositories shared the same search notebooks. This is one implementation lineage for those files. The [network notebook](https://github.com/icecrasher321/Erdos-Straus-Conjecture-Networks/blob/ac6712c2d99352cd42ba3b863cb17bfb466f61a0/Project_Code_Organized.ipynb) enumerates distinct triples recursively. The [few-primes notebooks](https://github.com/aswatkin/Remarks-on-Egyptian-Fractions-For-Few-Primes/tree/ca2400f619838078b0e85c2b349dfb7baf162074) concern a different denominator restriction.

In the [covering notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and [scale experiment](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_kaggle_scale_prover.ipynb), the test assigns `n = p * p`. The reported observed maximum 159 does not give a universal bound. For Pyle's $p=763056885361$, [our exact Python check](../scripts/check_examples.py) verifies primality, the specified Tier 3 factor condition, Jacobi symbol $+1$ at **all** admissible offsets through 159, and a decomposition at 179. We make no claim here about minimality of 179. These finite checks use Python integers. The general obstruction is proved in Lean.
