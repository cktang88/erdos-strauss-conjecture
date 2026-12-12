# Independent review of the first three offsets

**Verdict, December 11, 2026.** I found no gap in [Mordell.lean](../../ESC/Mordell.lean) or the matching [research note](../Mordell.md). The result characterizes exactly when the first three candidates fail, for every positive integer input. A survivor may have a solution at a later denominator.

## Scope compared with the literature

I checked [Di Vito's depth criterion and sharp Mordell theorem](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/89321c2fdb7366d00aedf859f7a10a04ab2b51c4/PAPER.md), [Adeel-19U's table proof](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d74577bf5fb81ad1e1a9e733e5376aff732df72/ErdosStraus/Mordell.lean), and [ProjectThreefold's distinct-denominator version](https://github.com/ProjectThreefold/ErdosStrausMordell/blob/a906bcd205d050bc5f53e3304566fca2fab014bc/ErdosStrausMordell/Basic.lean). These do not supply assumptions to the local proof. For offset 11, [Bebeshin](https://doi.org/10.5281/zenodo.24603677) analyzes a restricted test, while [RakTikoo](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9) discusses the all-square class. [Alderliefste's December 6 preprint](https://hexagonmath.org/2612.00589) treats failure at one prescribed shift asymptotically. The local result is an exact criterion for each input, including composites, and checks all four possible maximal sets at 11.

## Checks

1. The range $0<t\le12$ with $4x=n+t$ picks out exactly $\lfloor n/4\rfloor+1,\ldots,\lfloor n/4\rfloor+3$. The proof does not need to order $y,z$. A pair of divisors of $nx$ with sum divisible by $t$ always suffices. Primality of $t$ is used only in the converse in `atOffset_iff_pair_of_prime`, including the case where $t$ divides $nx$.
2. The test at 7 uses evenness of $(n+7)/4$, which follows from failure at 3. The test at 11 strips exactly one guaranteed factor of 3. Even when further factors of 3 remain, every divisor of $3b$ is either $d$ or $3d$ for some $d\mid b$.
3. Independently enumerating all 2,048 subsets $S$ of residues modulo 11, requiring $1\in S$ and forbidding a pair summing to 0 in $S\cup3S$, gave the four maximal sets $\{1,2,4\}$, $\{1,2,6\}$, $\{1,3,6\}$, $\{1,3,4,5,9\}$. This confirms the single-list condition. Taking the union of the four lists would change the theorem.
4. For $1\le n\le10{,}000$ I compared the stated residue conditions with an independent search. For each candidate $x$, put $B=nx$ and test divisors $D\mid B^2$ for divisibility of both $B+D$ and $B+B^2/D$ by $4x-n$. Both methods give exactly the same failures, namely $1,1201,1369,2521,2689,4489,7561,9601$. The value 1 lies outside the conjecture. I also checked positivity and the cleared equation for the four later certificates in the research note.
5. Lean 4.36.0 checked a fresh copy of the source. Axiom reports for `sol_of_not_mordell`, `atOffset_iff_pair_of_prime`, the three `no_offset` equivalences, both residual equivalences and `thirdResidual_of_not_sol` contained only `propext`, `Classical.choice` and `Quot.sound`.

Reviewed SHA-256 prefixes were `e43fb4f02f16` for Basic, `6ac1ecaf7d08` for Mordell and `3f72940c1aff` for its research note.
