# Program B · Map the barrier

[Program](../PROGRAM.md#b-map-the-barrier) · [Hard primes](../research/HardPrimes.md) · [Dead ends](../research/DeadEnds.md)

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| B1 | Lean: the two-term divisor criterion, the polynomial bounds $x\le3p/4$, $y\le3p^2/2$, $z\le9p^4/8$, and the sign lemma of [HardPrimes](../research/HardPrimes.md). Prior work to credit: the lemma is Bright–Loughran, Corollary 1.3, which goes back to Yamamoto 1965 ([Literature, December 20](../research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction)) | Open | — |
| B2 | Pseudo-primes: run the Type I and Type II tests, with $n$ in place of $p$, on non-square composite $n$ in the six Mordell classes below $10^7$. Report those with no coprime solution of either type, and what information distinguishes them from primes | First milestone done (finite); see the log | — |
| B3 | Hard-prime suite: extend [hard_primes.py](../scripts/hard_primes.py) to search for the latest first Type II index in windows up to $10^{14}$; keep the 20 hardest primes in a table here | Open | — |
| B4 | From B2: state and prove a barrier theorem of the form "no argument using only X can force a solution". For X = local conditions plus the Brauer–Manin pairing, Bright–Loughran show X cannot *forbid* a solution; a barrier of this form needs an instance, from a model outside the family, where X holds and no solution exists ([Literature, December 20](../research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction)) | Open | — |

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
