module

public import ESC.VariableForm

@[expose] public section

/-! A negative coefficient from two representations by the form x² + 2y². -/

namespace ESC.NormDescent
open scoped NumberTheorySymbols

variable {p x y s t b : ℕ}

private theorem shift (hp : p.Prime) (hm : Mordell p)
    (hs : p+2*b^2=s^2+2*(3*t)^2) (hl : 0 < 3*t+b) (hb : 3*t+b < p) :
    J((3*t+b : ℕ) | p) = 1 := by
  have hc : ((3*t+b : ℕ) : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.coprime_of_lt_prime hl.ne' hb hp).symm
  refine (jacobiSym.eq_one_or_neg_one hc).resolve_right ?_
  intro hn
  obtain ⟨r,hr,hd,hj⟩ := GlobalII.negative_prime hl hn
  have hr11 : 11 ≤ r := by
    by_contra! h
    have := hm.small_symbol hr.pos h
    omega
  have h1 := (Nat.modEq_zero_iff_dvd.mpr hd)
  have h2 : p ≡ s^2 [MOD r] := by
    apply Nat.ModEq.add_right_cancel' (2*b^2)
    rw [hs]
    apply Nat.ModEq.add_left
    apply Nat.ModEq.mul_left
    apply Nat.ModEq.add_right_cancel' (3*t*b)
    rw [show (3*t)^2+3*t*b=(3*t+b)*(3*t) by ring,show b^2+3*t*b=(3*t+b)*b by ring]
    exact (by simpa using (h1.mul_right (3*t)).trans (by simpa using (h1.mul_right b).symm))
  have h := VariableForm.transfer (p:=p) (by simp [Mordell] at hm;omega)
    (hr.odd_of_ne_two (by omega)) hj (Nat.coprime_one_left r) (x:=s) (by simpa using h2)
  simp at h

/-- The negative mixed coordinate is already below p/4 after removing a
factor 3 from both coordinates of the second representation. -/
theorem supply (hp : p.Prime) (hm : Mordell p) (hlarge : 16*b^2 < p)
    (hb : 0 < b) (hx : J(x | p) = -1)
    (he : p=x^2+2*y^2) (hs : p+2*b^2=(3*s)^2+2*(3*t)^2) :
    4*(x*t+y*s) < p ∧ J((x*t+y*s : ℕ) | p) = -1 := by

  have hl : 3*t+b < p := by nlinarith [sq_nonneg s, Nat.le_self_pow (by decide : 2 ≠ 0) t, Nat.le_self_pow (by decide : 2 ≠ 0) b]
  have hj := shift hp hm hs (by omega) hl
  have hbound : 18*(x*t+y*s)^2 ≤ p*(p+2*b^2) := by
    conv_rhs => rw [hs,he]
    nlinarith only [sq_nonneg ((x:ℤ)*s-2*y*t)]
  have hbnd : 4*(x*t+y*s) < p := by
    nlinarith [Nat.mul_lt_mul_of_pos_left hlarge hp.pos]
  refine ⟨hbnd,?_⟩
  have h6 := hm.small_symbol (d:=6) (by decide) (by decide)
  have hsq : 6*x*(x*t+y*s)*(3*t+b) ≡ (x*(3*t+b)+3*y*s)^2 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (p*(b^2+y^2))
    have eq : 6*x*(x*t+y*s)*(3*t+b)+p*(b^2+y^2) = (x*(3*t+b)+3*y*s)^2+p*(9*t^2) := by
      nlinarith only [congrArg (· * x^2) hs,congrArg (· * (9*t^2)) he,congrArg (· * b^2) he,
        congrArg (· * y^2) hs]
    rw [eq]
    simp [Nat.ModEq]
  have hc : J((6*x*(x*t+y*s)*(3*t+b) : ℕ) | p) = J(((x*(3*t+b)+3*y*s)^2 : ℕ) | p) := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show _ % p = _ % p from hsq)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,
    jacobiSym.mul_left,jacobiSym.mul_left,hj,hx,h6,jacobiSym.pow_left] at hc
  have hn : 0 < x*t+y*s := by
    have hxp : 0 < x := by
      by_contra! hz
      rw [show x=0 by omega,Nat.cast_zero,jacobiSym.zero_left hp.one_lt] at hx
      contradiction
    have hyp : 0 < y := by
      by_contra! hz
      have h : p=x*x := by rw [he,show y=0 by omega];ring
      rcases hp.eq_one_or_self_of_dvd x ⟨x,h⟩ with h'|h' <;> nlinarith
    by_cases ht : t=0
    · have : 0 < s := by nlinarith
      positivity
    · positivity
  have hco : ((x*t+y*s : ℕ) : ℤ).gcd p=1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.coprime_of_lt_prime hn.ne' (by omega) hp).symm
  refine (jacobiSym.eq_one_or_neg_one hco).resolve_left ?_
  intro hz
  rw [hz] at hc
  nlinarith only [hc,sq_nonneg (J(((x*(3*t+b)+3*y*s : ℕ) : ℤ) | p))]

end ESC.NormDescent
