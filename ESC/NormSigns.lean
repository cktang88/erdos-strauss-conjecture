module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Selected elementary deductions used in the accompanying paper arguments.
Fourier inversion and the approximation error are hypotheses below.
No assumption on external manuscripts is built into this file.
-/

namespace ESC.NormSigns

/-- A signed head beating an upper bound on the absolute tail suffices.
The first hypothesis is the normalized Fourier count. -/
theorem signedHead {I : Type} (A B : Finset I) (d w : I → ℝ) (scale : ℝ)
    (hits : ℕ) (inv : scale * hits = 1 + (∑ h ∈ A, d h) + (∑ h ∈ B, d h))
    (tail : ∀ h ∈ B, |d h| ≤ w h)
    (win : (∑ h ∈ B, w h) < 1 + (∑ h ∈ A, d h)) : 0 < hits := by
  have lower : (∑ h ∈ B, -w h) ≤ ∑ h ∈ B, d h :=
    Finset.sum_le_sum (fun h hh => (abs_le.mp (tail h hh)).1)
  rw [Finset.sum_neg_distrib] at lower
  by_contra! h
  have hz : hits = 0 := by omega
  simp only [hz, Nat.cast_zero, mul_zero] at inv
  linarith

/-- A small correlation forces a translate with more than the specified
normalized multiplicity in every class. Here u is N times the mass.
Use a = 1/4 and b = 1/2 for the multiplicity variant. -/
theorem translate {G I : Type} [Fintype G] [Fintype I]
    (u f : G → I → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (approx : ∀ g j, |f g j - (u g j - 1)| ≤ 1-b-a)
    (win : (∑ g, ∏ j, (f g j)^2) < (a^2)^Fintype.card I) :
    ∀ g, ∃ j, b < u g j := by
  classical
  intro g
  by_contra! bad
  have bound (j : I) : a^2 ≤ (f g j)^2 := by
    have hf : f g j ≤ -a := by linarith [(abs_le.mp (approx g j)).2, bad j]
    nlinarith [mul_nonneg (show 0 ≤ -a - f g j by linarith)
                          (show 0 ≤ a - f g j by linarith)]
  have hprod : (∏ _j : I, a^2) ≤ ∏ j, (f g j)^2 :=
    Finset.prod_le_prod₀ (fun _ _ => sq_nonneg a) (fun j _ => bound j)
  rw [Finset.prod_const, Finset.card_univ] at hprod
  exact (not_lt_of_ge (hprod.trans (Finset.single_le_sum
    (f := fun t => ∏ j, (f t j)^2)
    (fun _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    (Finset.mem_univ g)))) win

/-- Decode the norm factorization without division. -/
theorem normEquation {p q s w a v : ℤ} (hq : 0 < q)
    (hs : p+s = 4*q*a) (hw : p+w = 4*q*v) (hn : s*w = p^2+4*q) :
    4*q*a*v = p*(a+v)+1 := by
  have prodEq : (4*q*a-p)*(4*q*v-p) = p^2+4*q := by
    rwa [show 4*q*a-p = s by linarith, show 4*q*v-p = w by linarith]
  apply mul_left_cancel₀ (show (4:ℤ)*q ≠ 0 by positivity)
  linarith

/-- The cleared unit fraction identity. -/
theorem triple {p q a v : ℤ} (h : 4*q*a*v = p*(a+v)+1) :
    let x := q*a
    let y := q*v
    let z := p*q*a*v
    4*x*y*z = p*(x*y+x*z+y*z) := by
  dsimp only
  linear_combination p*q^2*a*v*h

end ESC.NormSigns
