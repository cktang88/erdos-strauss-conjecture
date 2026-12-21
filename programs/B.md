# Program B · Map the barrier

[Program](../PROGRAM.md#b-map-the-barrier) · [Hard primes](../research/HardPrimes.md) · [Dead ends](../research/DeadEnds.md)

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| B1 | Lean: the two-term divisor criterion, the polynomial bounds $x\le3p/4$, $y\le3p^2/2$, $z\le9p^4/8$, and the sign lemma of [HardPrimes](../research/HardPrimes.md). Prior work to credit: the lemma is Bright–Loughran, Corollary 1.3, which goes back to Yamamoto 1965 ([Literature, December 20](../research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction)) | Open | — |
| B2 | Pseudo-primes: run the Type I and Type II tests, with $n$ in place of $p$, on non-square composite $n$ in the six Mordell classes below $10^7$. Report those with no coprime solution of either type, and what information distinguishes them from primes | First milestone done (finite). Second milestone, December 21: numerator models with no solution; see the log | — |
| B3 | Hard-prime suite: extend [hard_primes.py](../scripts/hard_primes.py) to search for the latest first Type II index in windows up to $10^{14}$; keep the 20 hardest primes in a table here | Open | — |
| B4 | From B2: state and prove a barrier theorem of the form "no argument using only X can force a solution". For X = local conditions plus the Brauer–Manin pairing, Bright–Loughran show X cannot *forbid* a solution; a barrier of this form needs an instance, from a model outside the family, where X holds and no solution exists ([Literature, December 20](../research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction)) | Instances given December 21 ([log](#december-21-2026--b2-second-milestone-and-b4-numerator-models)), unreviewed | — |

## Log

Append one entry per round: date, milestone, outcome, reviewer.

### December 14, 2026 · B2, first milestone

*Gate:* if composites behave like primes, what is left is still (D), but the data would give no sign that a proof needs structure only primes have. Type B. *Expected outcome:* no non-square misses. *Kill criterion tested:* C2.

[pseudo_primes.py](../scripts/pseudo_primes.py) runs the residual pipeline (early offsets 3, 7, 11, then the complete QuickII range $3i^2\le M$) with $n$ in place of $p$. Every test is an algebraic identity valid for any $n\equiv1\bmod4$. Each hit is converted to an explicit triple and checked exactly. A **coprime hit** is a Type I or Type II triple in the sense of Elsholtz and Tao: $n$ divides one or two denominators and the others are coprime to $n$. The script reports the first hit and the first coprime hit.

| $n<10^7$ in the six classes | Inputs | No hit | No coprime hit | Latest first coprime QuickII index |
|---|---|---|---|---|
| Primes | 20,513 | 0 | 0 | 27 at 8803369 |
| Non-square composites | 50,195 | 0 | 0 | 40 at $1044241=11\cdot59\cdot1609$ |
| Odd squares | 721 | 219 | 721 | — |

* **Coprime hits: exactly the non-squares.** Every non-square composite has a coprime hit and no odd square has one. The square half is [Elsholtz–Tao, Prop. 1.6](https://arxiv.org/abs/1107.1010): $f_I(n)=f_{II}(n)=0$ for every odd square. The non-square half is finite evidence.
* **Composites are comparable to primes.** The latest first coprime index is 40 for composites, from 2.5 times as many inputs, against 27 for primes. The next latest composites are $163801=11\cdot14891$ at 30 and $6207601=17\cdot37\cdot71\cdot139$ at 27. Without the coprime condition the composite maximum is 18, because a factor shared with $n$, often 11, gives an early hit.
* **Squares that hit at all inherit from a divisor.** Of the 721 squares $k^2$, all 440 with a prime factor $3\bmod4$ in $k$ hit, and so do the 62 others with composite $k$, always with $\gcd(x,n)>1$. The 219 squares with no hit are exactly the $\ell^2$ with $\ell\equiv1\bmod4$ prime.
* **Near-squares are easy.** For $n=mk^2$ with $m\in\{1009,1129,1201,1801,1969,2041\}$, the six smallest squarefree non-squares in the classes, and $11\le k\le3000$ coprime to 210, all 4,110 inputs have a coprime hit. The latest first coprime QuickII index is 9.
* **Pseudo-squares (reviewer's computation, not in a repository script).** Non-square $n=pp'$ with $p'\equiv p\bmod4\prod_{\ell\le B}\ell$, so $(\ell/n)=1$ for every prime $\ell\le B$: for $B=29,47,71,101$, six inputs each up to about $10^{43}$, all 24 have a coprime hit, 22 at an early offset and two at QuickII index 4 and 5. In $[10^{10},10^{10}+5\cdot10^8)$, among inputs that are squares modulo every prime up to 47, 254 primes reach index 17 at most and 574 non-square composites reach 19, all with coprime hits. A Jacobi symbol trivial on small primes does not delay the pipeline, as [HardPrimes](../research/HardPrimes.md) predicts: the obstruction runs through the prime factors of $M+i$.

**Conclusion (finite evidence).** For coprime hits, the line between success and failure below $10^7$ is whether $n$ is a square, equivalently whether the Jacobi symbol $(\cdot/n)$ is principal. It is not whether $n$ is prime. This triggers the kill criterion of [C2](C.md). The data give no sign that a proof needs structure that only primes have; this is a heuristic, not a theorem. Read this way, the target is: a nonprincipal real character modulo $n$ forces a coprime solution. That sentence is type D on its own. It is recorded as the boundary that any program C mechanism must respect: positive at every non-square, zero at every odd square.

*Reviewer:* independent agent, December 14 ([report](../research/reviews/B2.md)). Confirmed the identities (12,850,373 fired tests below $2\cdot10^5$, all valid), the table and the counts. Corrections applied: the script now checks coprimality, as B2 requires; the composite maximum is 40, not 18; the misses among squares are the $\ell^2$ with $\ell\equiv1\bmod4$, not all prime squares; Prop. 1.6 concerns coprime solutions only; the inference about proofs is a heuristic.

### December 21, 2026 · B2 second milestone and B4: numerator models

*Gate:* if a family of inputs passes every local and sign condition and still has no solution, what is left at a residual prime is unchanged, but any argument that also applies to that family is refuted. Type B. *Expected outcome:* such inputs exist among Schinzel's numerators. *Kill criterion:* none.

**The models.** For a prime $p$ and $j\ge1$, $4j/p=1/x+1/y+1/z$ in positive integers exactly when $4/p$ has a solution with all three denominators divisible by $j$ (divide by $j$). So numerator $4j$ is a sub-problem of the equation at the same prime. Unlike the squares and composites of the first milestone, these inputs are primes, and many have no solution.

| $j$ | Numerator | Primes $p<2\cdot10^7$ with no solution | Largest |
|---:|---:|---:|---:|
| 1 | 4 | 0 | — |
| 2 | 8 | 5 | 241 |
| 3 | 12 | 20 | 12241 |
| 4 | 16 | 35 | 83449 |
| 5 | 20 | 61 | 2763601 |
| 6 | 24 | 152 | 620929 |
| 7 | 28 | 154 | 1532161 |
| 8 | 32 | 258 | 3991681 |
| 9 | 36 | 478 | 11892169 (range-limited) |
| 10 | 40 | 550 | 10480009 (range-limited) |

Computation: [numerator_fails.c](../scripts/numerator_fails.c), complete search over $p/m<x\le3p/m$. [numerator_controls.py](../scripts/numerator_controls.py) reproduces the lists below 3000 for numerators 4 to 20 with independent code and, with `--big`, re-checks 12/12241, 16/83449 and 20/2763601 exhaustively. Numerators 5, 6 and 7 have no failing prime below $2\cdot10^7$.

* **They sit where the equation is hard.** For numerator 12 every failing prime above 37 is $1\bmod24$, and the list contains 1129 and 2521, two of the smallest primes in the six Mordell classes. So $4/1129$ and $4/2521$ have solutions, but none with all denominators divisible by 3.
* **Margin at a hard prime.** At 8803369 the sub-problem is solvable for every $2\le j\le29$ and first fails at $j=30$.

**Prior work.** The lists for numerators up to 15 are in [Pomerance and Weingartner, *Exceptions to the Erdős–Straus–Schinzel conjecture*](https://arxiv.org/abs/2511.16817) (Table 1: for 8 the exceptions 1, 2, 3, 11, 17, 131, 241 up to $10^{13}$; for 12 the largest is 12241). Their Theorem 1.1: any threshold $n_m$ beyond which $m/n$ is always solvable is at least $\exp(m^{1/3+o(1)})$. Theorem 1.2: for $m\ge6.52\cdot10^9$ some prime in $(m^2,2m^2)$ has no solution. Read through a fetch tool; proofs not checked. The repository had not recorded this paper. Not claimed as new here: the lists. What is added: reading numerator $4j$ as a restriction of the same equation, the lists for 16 to 40, and the Brauer–Manin statement below.

**B4, a barrier with witnesses (paper argument, instances checked by the script).** Let $X$ be: an integral point at every prime, a positive real point, and the Brauer–Manin pairing. $X$ holds and no solution exists at $(4j,p)=(8,11),(8,17),(8,241),(12,73),(12,1129),(12,2521),(12,12241),(16,2521),(16,83449),(20,2521),(20,2763601)$.

*Proof.* Scaling $u\mapsto\lambda u$ identifies all the surfaces $m\,u_1u_2u_3=n(u_1u_2+u_1u_3+u_2u_3)$ over $\mathbb Q$ and fixes the quaternion algebra $\mathcal A=(-u_1/u_3,-u_2/u_3)$, which generates the Brauer group modulo constants ([Bright–Loughran](https://arxiv.org/abs/1908.02526), Theorem 1.6). At a point with nonzero coordinates the local invariant of $\mathcal A$ is the Hilbert symbol. At a positive real point it is $-1$. Take a signed integer solution $P$ with nonzero coordinates, for instance $(1,-4,-44)$ for $8/11$; by reciprocity its symbols multiply to 1. For $n$ an odd prime not dividing $m$ and an $n$-adic unit $a$, the point $(a,\ na/(ma+n(a-1)),\ -1)$ is integral at $n$ with second coordinate of valuation one, so its symbol at $n$ is the Legendre symbol of $a$ and takes both values. Use a positive real point, $P$ at every prime other than $n$, and at $n$ the local point whose symbol makes the product 1. That adelic point is in the Brauer–Manin set, and the search shows no positive integer solution. $\square$

Multiplying by $j$ puts these adelic points on the surface for $4/p$ itself with every coordinate divisible by $j$. So they are explicit failures of strong approximation for positive integer points on the Erdős–Straus surface at $p=1129$, 2521 and 2763601 that the Brauer–Manin obstruction does not explain. Bright–Loughran's Theorem 1.9 proves such failures exist without exhibiting one.

**What the models lack.** Only the freedom to use a denominator prime to $j$. Every local, sign and reciprocity input of this repository is the same for $4/p$ and for its restriction to denominators divisible by $j$.

**Consequences.**
1. **A control for every proposal.** Replace 4 by $4j$, or equivalently require $j$ to divide every denominator, and evaluate the mechanism at $(8,241)$, $(12,1129)$, $(12,2521)$, $(12,12241)$, $(16,83449)$ and $(20,2763601)$. A mechanism that still produces a solution there is refuted. This applies to every type G or X proposal and to the candidates of C1: a positivity identity that holds uniformly in $j$ must vanish at these pairs.
2. **Size alone cannot be the reason.** By Pomerance–Weingartner an argument that works for every numerator once $p$ exceeds a polynomial in the numerator proves a false statement. A proof has to use something special to 4, or to small numerators (5, 6 and 7 show no exception).
3. **A proof must see the residue of the solution.** At 1129 and 2521 every solution has a denominator prime to 3; at 2763601, one prime to 5. An argument blind to the class of the denominators modulo small primes cannot work.

*Reviewer:* not yet reviewed (the user asked for speed on December 21). The exhaustive re-check of the three largest controls and the Brauer–Manin instances run in the script. `scripts/check.sh` was not run: no Lean toolchain in the workspace.
