# Independent review of the third offset

**Verdict, December 11, 2026.** I found no gap in [Eleven.lean](../../ESC/Eleven.lean). The equivalence `no_eleven_iff_factors` applies to positive integers $n\equiv1\pmod{12}$ and tests the prescribed denominator $(n+11)/4$. It imposes no primality hypothesis on $n$. Rebuilding Basic, Mordell and Eleven in a fresh directory with Lean 4.36.0 and importing Eleven gave only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit. The reviewed SHA-256 prefix was `fd50f2683f4b`.

## Both implications

Put $N=(n+11)/12$ and $b=nN$. Because $12\equiv1\pmod{11}$, we have $N\equiv n\pmod{11}$. The four-list test in [Mordell.lean](../../ESC/Mordell.lean) excludes multiples of 11 under failure, so $b$ is a nonzero square modulo 11.

If some divisor lies outside the square subgroup, a least such divisor is prime by multiplicative closure. Call it $q$. The lists force $q\equiv2$ or $6$. For every divisor $j$ of $b/q$, both $j$ and $qj$ occur in the same list. Intersecting these conditions restricts **all** residues of divisors of $b/q$ to $\{1,2\}$ or to $\{1,6\}$. Since $b$ is a square modulo 11 and $q$ is a nonsquare, at least one more prime $r$ has residue different from 1. Applying the same argument to the two-element list forces every divisor of $b/(qr)$ to be 1 modulo 11.

Conversely any divisor of $qrc$ splits into divisors of the individual factors. With every divisor of $c$ congruent to 1, the only possible residues are $1,q,r,qr$ modulo 11. The three unordered possibilities give exactly the last three lists. This argument counts multiplicity and does not assume pairwise coprimality.

## Stress tests

I checked primality by trial division and independently enumerated both factors of $(px)^2$ for $x=(p+t)/4$. For each divisor $d$ of $(px)^2$, I required both $d+px$ and $(px)^2/d+px$ divisible by $t$. This keeps the second congruence even at the composite offset 15.

| $p$ | Factorization of $b$ | Exceptional residues | All divisor residues mod 11 | First successful $t$ | $(x,y,z)$ |
|---:|---|---|---|---:|---|
| 1201 | $101\cdot1201$ | 2,2 | 1,2,4 | 23 | (306,15980,172727820) |
| 94441 | $17\cdot463\cdot94441$ | 6,6 | 1,3,6 | 27 | (23617,82607972,85817374320172) |
| 174241 | $13\cdot1117\cdot174241$ | 2,6 | 1,2,6 | 23 | (43566,330042766,11817684716869533) |

All three fail at offsets 3, 7, 11, 15 and 19. The middle example also fails at 23. I checked the displayed triples in the exact integer equation. These cases rule out a universal fallback using only 15 and 19, even within each exceptional pattern.

I also ran all 15 negative tests in a temporary Lean 4.36.0 file with `lean -s 131072`, using the proof pattern below for each $(p,x)$. Every axiom audit returned only the three standard axioms.

```lean
import ESC.Completion
open ESC
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
example : ¬ Completes 174241 43565 := by
  have hp : Nat.Prime 174241 := by norm_num
  rw [← testFirst_iff hp (by decide) (by decide) (by decide) (by decide)]
  decide +kernel
```

## Source comparison

[Bebeshin, Theorem 3.2 and Corollary 4.1](https://doi.org/10.5281/zenodo.24603678) treat selected prime classes, including the exceptional patterns for $p\equiv2,6\pmod{11}$ after removing the factor $p$ from $b$. The mixed example has $p\equiv1$ and both exceptional factors in $N$. [Liu, Proposition 1](https://doi.org/10.5281/zenodo.24885066) gives the exact two-branch divisor test. [RakTikoo’s AI-assisted archive](https://github.com/RakTikoo/erdos-straus-certified-results) discusses the all-square class at shift 11. [Di Vito’s Lean project](https://github.com/DiVitoTommaso/egyptian-fractions-depth) studies depth and the first two denominators. These are context for the review. The search does not establish priority.
