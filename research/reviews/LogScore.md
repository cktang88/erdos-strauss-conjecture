# Independent review of signed logarithmic measurements

December 12, 2026 Chicago. I recompiled [LogScore](../../ESC/LogScore.lean) at SHA-256 prefix `7ee6d5b88dbc`. All five public theorems used only `propext`, `Classical.choice` and `Quot.sound`. **No gap found.** The conclusion for arbitrary rational signs assumes `PrimeLogs`.

## External theorem scope

The [Comparator statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ComplexLogarithms.lean) lists joint algebraic independence of $\pi$ and all real prime logarithms over the algebraic numbers in $\mathbb C$. The [configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ComplexLogarithms.json) directs verification to [NumericalPeriods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean), which uses [PiAndPrimeLogs.assembled](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/EulerPi.lean). I inspected these sources and did not rebuild the external library. The full Schanuel statement is unnecessary here.

I checked this implication from the stated hypothesis independently in Lean 4.36.0. It drops the $\pi$ coordinate, restricts scalars to $\mathbb Q$ and pulls back through $\mathbb R\to\mathbb C$.

```lean
import ESC.LogScore
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic
open ESC.LogScore
local notation "Qbar" => algebraicClosure ℚ ℂ
theorem fromJoint
    (h : AlgebraicIndependent Qbar (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))) :
    PrimeLogs := by
  have hs := h.comp (some : Nat.Primes → Option Nat.Primes) (Option.some_injective _)
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  exact hs.restrictScalars (algebraMap ℚ Qbar).injective
#print axioms fromJoint
```

## Adversarial controls

The exponent vector $2e_q+e_r$ has a unique coordinate at least two, determining $q$, after which subtraction determines $r$. The diagonal gives $3e_q$. The weights must be rational in this argument. Arbitrary real weights could cancel even distinct monomials.

At $p=7561,t=39$, $K=73720=19\cdot97\cdot40$. Both 19 and 97 give Euler residue $7560$ modulo $7561$. Direct substitution into [Encounter.Test](../../ESC/Encounter.lean) gives witnesses $(D,E)=(20,80),(800,2)$ for $(q,r)=(19,97)$ and $(800,2)$ for $(97,19)$. Opposite signs on these two edges cancel a symmetric logarithmic product. The oriented sum is $\log19\log97(\log19-\log97)\ne0$, even unconditionally for this particular example. Two witnesses of the same edge give only one term, so cancellation inside the coefficient of that edge remains possible.

The set of edges already filters by existence of a full witness. Its nonemptiness is exactly the original target. Positive constant weights work without any independence hypothesis. For signed weights, independence gives no magnitude bound or procedure deciding whether the sum vanishes from a finite-precision estimate. An application toward existence needs a separate proof of nonvanishing from data available before finding a hit.
