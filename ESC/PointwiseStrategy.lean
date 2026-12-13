module

public import ESC.ProjectiveTensor

@[expose] public section

/-! A parity obstruction for a family of projected comparisons. -/
namespace ESC.PointwiseStrategy

open scoped NumberTheorySymbols
open ProjectiveTensor

variable {p q h n : ℕ}

/-- Two adjacent comparisons with the same multiplier on opposite legs
transport a sign in the absence of a solution. -/
theorem cancel (hp : p.Prime) (ho : p%4=1) (hn : ¬ Sol p)
    {a b c : ℕ} (hl : Pair p (q*a) b) (hr : Pair p c (q*b)) :
    J(a | p) = J(c | p) := by
  have h₁ := positive hp ho hn hl
  have h₂ := positive hp ho hn hr
  rw [mul_comm q a,mul_assoc] at h₁
  rw [Nat.cast_mul,jacobiSym.mul_left] at h₁ h₂
  have he : J(a | p) * J(((q*b : ℕ) : ℤ) | p) = J(c | p) * J(((q*b : ℕ) : ℤ) | p) :=
    h₁.trans h₂.symm
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₁) he

/-- An odd period on projected labels forces every early even index
to have the sign of the zeroth, when odd indices multiply by q. -/
theorem force_even (hp : p.Prime) (ho : p%4=1) (hh : Odd h)
    (X : ℕ → ℕ) (ht : ∀ i < 2*n+h, Even i → X (i+1) = q * X i)
    (hc : ∀ i, 0 < i → i ≤ 2*n → Pair p (X i) (X (i+h)))
    (hs : J(X 0 | p) ≠ J(X (2*n) | p)) : Sol p := by
  by_contra hn
  apply hs
  have step (m : ℕ) (hm : m ≤ n) : J(X 0 | p) = J(X (2*m) | p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      apply (ih (by omega)).trans
      have hl := hc (2*m+1) (by omega) (by omega)
      have hr := hc (2*(m+1)) (by omega) (by omega)
      rw [ht (2*m) (by omega) (even_two_mul m)] at hl
      have hv : Even (2*m+1+h) := by
        obtain ⟨u,hu⟩ := hh
        exact ⟨m+u+1,by omega⟩
      rw [show 2*(m+1)+h=2*m+1+h+1 by omega,ht _ (by omega) hv] at hr
      exact cancel hp ho hn hl hr
  exact step n le_rfl

end ESC.PointwiseStrategy
