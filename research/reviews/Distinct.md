# Independent review of distinctness and the statement

**Verdict, December 11, 2026.** The claims in [Distinct.md](../Distinct.md) match the formal results. I found no gap in [Distinct.lean](../../ESC/Distinct.lean) or [Statement.lean](../../ESC/Statement.lean). They establish an equivalence of existence problems, leaving the residual prime case open.

## Scope and source checks

I compared the target with [the current DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), [Elsholtz–Tao, equation (1.1)](https://arxiv.org/pdf/1107.1010v6#page=2), and [Ionascu–Wilson, Theorem 1.1](https://arxiv.org/pdf/1001.1100v1#page=2). The local rational definitions match the two input ranges, positivity and ordering conventions. I checked [Adeel-19U’s existing equivalence](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d74577bf5fb81ad1e1a9e733e5376aff732df72/ErdosStraus/Distinct.lean#L194), the [ProjectThreefold splitting argument](https://github.com/ProjectThreefold/ErdosStrausMordell/blob/a906bcd205d050bc5f53e3304566fca2fab014bc/README.md#L39) and [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952). The local proof uses none of these sources as a Lean dependency.

- The bare polynomial equation admits zero denominators. I checked that `Eqn 2 0 0 1` holds even though the corresponding rational equality fails in Lean. The positive hypotheses on `eqn_iff_rat`, `Sol`, and `Strict` exclude this case.
- I checked both `Sol 2` and the negation of `Strict 2`. Thus the change in threshold from 2 to 3 is essential. For input 3, the repeated triple (1, 6, 6) converts to a strict solution.
- A repeated denominator can be moved into the last two positions by symmetry of the equation. Odd input forces this denominator even. For even input the two-term construction works without any parity assumption on the repeated term. Splitting the larger denominator of a two-term solution produces a strict triple because the larger denominator exceeds one for every input above two.
- A prime congruent to one modulo four cannot have a repeated solution. This conclusion does not extend to all composites in that class. I checked `¬ Repeated 5` and the repeated triple (504, 289296, 289296) at 2009.
- Scaling by a positive factor preserves the equation and positivity. Conversely every input at least two admits a prime divisor, so the prime equivalence does not discard any inputs.

## Independent Lean checks

I copied `Basic.lean`, `Distinct.lean` and `Statement.lean` into a temporary source tree, compiled them there with Lean 4.36.0, then imported the fresh modules in a separate check. Both rational statements matched their intended signatures by definitional equality. The global equivalence follows just from the reviewed modules with the following proof.

```lean
import ESC.Distinct
import ESC.Statement
open ESC

example : Conjecture ↔ Problem242 := by
  rw [conjecture_iff_nat, problem242_iff_nat]
  constructor
  · exact fun h n hn => (sol_iff_strict hn).mp (h n hn.le)
  · intro h n hn
    rcases eq_or_lt_of_le hn with e | e
    · rw [← e]
      exact sol_two
    · exact (sol_iff_strict e).mpr (h n e)
```

The audit of this derived equivalence, the repeated-term and factor criteria, `strict_or_repeated`, `strict_iff_sol_and_gt_two`, the exclusion for primes congruent to one, `eqn_iff_rat`, `sol_of_dvd` and `conjecture_iff_primes` returned subsets of `propext`, `Classical.choice`, and `Quot.sound`. The reviewed SHA-256 prefixes were `e43fb4f02f16` for Basic, `8b992fc5491a` for Distinct, `bc1d4c055dd6` for Statement, and `8f32f34c624e` for the research note.
