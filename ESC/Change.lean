module

public import ESC.Inverse

@[expose] public section

/-! Changing both inverse residues by multiplying a missed modulus. -/

namespace ESC.Change

open Inverse
open scoped NumberTheorySymbols

variable {p g m r t c s e a d b u : ℕ}

/-- Actual factors exceed the old modulus. This includes a hit changing
both least residues, and initially allows either factor to be lifted. -/
def Above (p g m : ℕ) : Prop :=
  ∃ s e a, 4*g < s ∧ 4*g < e ∧ a ∣ m*g ∧
    4*(m*g) ∣ s+p ∧ s*e = 4*(m*g)*a+1

/-- A successful multiplier must exceed twice the square root of its
nonresidue coefficient. -/
theorem size (hg : 0 < g) (hs : 4*g < s) (he : 4*g < e)
    (had : m*g = a*d) (hd : 0 < d) (hprod : s*e = 4*(m*g)*a+1) :
    4*d < m^2 := by
  have h : 4*g < m*a := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*g)
    nlinarith only [hprod, Nat.mul_le_mul (show 4*g+1 ≤ s by omega)
      (show 4*g+1 ≤ e by omega),hg]
  apply Nat.lt_of_mul_lt_mul_right (a := g)
  linarith only [Nat.mul_lt_mul_of_pos_right h hd,congrArg (m * ·) had]

private theorem sign (hm : Mordell p) (hd : 0 < d) (had : m*g = a*d)
    (hdiv : 4*(m*g) ∣ s+p) (hprod : s*e = 4*(m*g)*a+1) :
    11 ≤ d ∧ d ≠ 12 := by
  have ho : p%4 = 1 := by simp [Mordell] at hm; omega
  have h := typeI_sign (s:=s) (a:=a) (e:=e) ho hd
    (dvd_trans (show 4*d ∣ 4*(m*g) from ⟨a,by rw [had];ring⟩) hdiv)
    (by rw [hprod,had];ring)
  constructor
  · by_contra! hl
    rw [hm.small_symbol hd hl] at h
    contradiction
  rintro rfl
  rw [show ((12:ℕ):ℤ) = ((4:ℕ):ℤ)*((3:ℕ):ℤ) by norm_num,jacobiSym.mul_left,
    hm.small_symbol (by decide : 0 < 4) (by decide),
    hm.small_symbol (by decide : 0 < 3) (by decide)] at h
  norm_num at h

theorem lower (hm : Mordell p) (hg : 0 < g) (hm' : 0 < m) (h : Above p g m) :
    7 ≤ m := by
  obtain ⟨s,e,a,hs,he,⟨d,had⟩,hdiv,hprod⟩ := h
  have hd := Nat.pos_of_mul_pos_left (show 0 < a*d by rw [←had];positivity)
  have hd' := (sign hm hd had hdiv hprod).1
  have := size hg hs he had hd hprod
  by_contra! hl
  nlinarith

private theorem residues (hf : Data p g r t c)
    (hdiv : 4*(m*g) ∣ s+p) (hprod : s*e = 4*(m*g)*a+1) :
    s ≡ r [MOD 4*g] ∧ e ≡ t [MOD 4*g] := by
  obtain ⟨hr,hr',ht,ht',heq,hpr⟩ := hf
  have hsr : s ≡ r [MOD 4*g] := by
    apply Nat.ModEq.add_right_cancel' p
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (by exact ⟨m,by ring⟩) hdiv)).trans
      (Nat.modEq_zero_iff_dvd.mpr hpr).symm
  have het : e ≡ t [MOD 4*g] := by
    have h₁ : r*t ≡ 1 [MOD 4*g] := by rw [heq];simp
    have h₂ : s*e ≡ 1 [MOD 4*g] := by
      rw [hprod,show 4*(m*g)*a = 4*g*(m*a) by ring]; simp
    calc
      e = 1*e := by simp
      _ ≡ r*t*e [MOD 4*g] := h₁.symm.mul_right _
      _ = r*e*t := by ring
      _ ≡ 1*t [MOD 4*g] := (((hsr.symm.mul_right e).trans h₂).mul_right _)
      _ = t := by simp
  exact ⟨hsr,het⟩

private theorem taller (hr : 0 < r) (hr' : r < 4*g) (hn : s ≠ r)
    (he : s ≡ r [MOD 4*g]) : 4*g < s := by
  by_contra! hl
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt hr'] at he
  rcases hl.eq_or_lt with h|h
  · rw [h, Nat.mod_self] at he; omega
  · rw [Nat.mod_eq_of_lt h] at he; contradiction

/-- Either branch at a row with both residues changed gives actual
factors above the old modulus. -/
theorem of_changed {R T C : ℕ} (hf : Data p g r t c) (hh : Data p (m*g) R T C)
    (hrn : R ≠ r) (htn : T ≠ t)
    (hit : C ∣ m*g ∨ ∃ a k, a ∣ m*g ∧ (a=C+k*R ∨ a=C+k*T)) : Above p g m := by
  obtain ⟨hr,ht⟩ := residues hf hh.2.2.2.2.2 hh.2.2.2.2.1
  have hR := taller hf.1 hf.2.1 hrn hr
  have hT := taller hf.2.2.1 hf.2.2.2.1 htn ht
  obtain ⟨_,_,_,_,he,hd⟩ := hh
  rcases hit with hc|⟨a,k,ha,h|h⟩
  · exact ⟨R,T,C,hR,hT,hc,hd,he⟩
  · exact ⟨R,T+4*(m*g)*k,a,hR,by omega,ha,hd,by rw [h];linarith only [he]⟩
  · refine ⟨R+4*(m*g)*k,T,a,by omega,hT,ha,?_,by rw [h];linarith only [he]⟩
    rw [add_right_comm]
    exact Nat.dvd_add hd (Nat.dvd_mul_right _ _)

/-- A small multiplier preserving either actual factor must be
supplied by one of two integers computed from the starting row. -/
theorem small {v : ℕ} (hm : Mordell p) (hg : 0 < g) (hf : Data p g r t c)
    (hu : r+p = 4*g*u) (hv : p*t+1 = 4*g*v) (hm' : 0 < m) (hb : m ≤ 6)
    (ha : a ∣ m*g) (hdiv : 4*(m*g) ∣ s+p) (hprod : s*e = 4*(m*g)*a+1) :
    (s = r ∧ m ∣ u) ∨ (e = t ∧ m ∣ v) := by
  obtain ⟨hr,ht⟩ := residues hf hdiv hprod
  by_cases hsr : s = r
  · obtain ⟨k,hk⟩ := hdiv
    refine Or.inl ⟨hsr,k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*g by omega)
    linarith only [hu,hk,hsr]
  by_cases het : e = t
  · obtain ⟨k,hk⟩ := hdiv
    subst e
    have h : 4*(m*g) ∣ p*t+1 := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (4*(m*g)) a)).mpr
      exact ⟨k*t,by linarith only [hprod,congrArg (· * t) hk]⟩
    obtain ⟨j,hj⟩ := h
    refine Or.inr ⟨rfl,j,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*g by omega)
    linarith only [hv,hj]
  have hs := taller hf.1 hf.2.1 hsr hr
  have he := taller hf.2.2.1 hf.2.2.2.1 het ht
  exact False.elim ((by omega : ¬ 7 ≤ m) (lower hm hg hm' ⟨s,e,a,hs,he,ha,hdiv,hprod⟩))

private theorem first_period (_hr : 0 < r) (hr' : r < 4*g) (hs : 4*g < s) (hs' : s < 8*g)
    (he : s ≡ r [MOD 4*g]) : s = r+4*g := by
  have h : s-4*g ≡ r [MOD 4*g] := by
    apply Nat.ModEq.add_right_cancel' (4*g)
    rw [Nat.sub_add_cancel hs.le]
    exact Nat.modEq_add_modulus_iff.mpr he
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (by omega : s-4*g < 4*g),Nat.mod_eq_of_lt hr'] at h
  omega

/-- Both actual factors at multiplier seven must be in the very next
period, and the original quotient satisfies an exact linear relation. -/
theorem seven_forced (hm : Mordell p) (hg : 0 < g) (hf : Data p g r t c)
    (hs : 4*g < s) (he : 4*g < e) (ha : a ∣ 7*g)
    (hdiv : 4*(7*g) ∣ s+p) (hprod : s*e = 4*(7*g)*a+1) :
    s = r+4*g ∧ e = t+4*g ∧ 11*a = 7*g ∧ 11*(c+r+t) = 5*g := by
  obtain ⟨d,had⟩ := ha
  have hd := Nat.pos_of_mul_pos_left (show 0 < a*d by omega)
  have hh := sign hm hd had hdiv hprod
  have hsz := size hg hs he had hd hprod
  have hd11 : d = 11 := by norm_num at hsz;omega
  subst d
  have hs' : s < 8*g := by
    by_contra! h
    nlinarith only [hprod,Nat.mul_le_mul h (show 4*g+1 ≤ e by omega),
      congrArg (g * ·) had,hg]
  have he' : e < 8*g := by
    by_contra! h
    nlinarith only [hprod,Nat.mul_le_mul (show 4*g+1 ≤ s by omega) h,
      congrArg (g * ·) had,hg]
  obtain ⟨hsr,het⟩ := residues hf hdiv hprod
  obtain ⟨hr,hr',ht,ht',heq,hpr⟩ := hf
  have es := first_period hr hr' hs hs' hsr
  have et := first_period ht ht' he he' het
  refine ⟨es,et,by omega,?_⟩
  rw [es,et] at hprod
  apply Nat.eq_of_mul_eq_mul_left hg
  linarith only [heq,hprod,congrArg (g * ·) had]

/-- The first possible multiplier is governed entirely by the original
row. This implication provides a direct hit without a previous success. -/
theorem seven_hit (hg : 0 < g) (hf : Data p g r t c)
    (hu : r+p = 4*g*u) (hu7 : 7 ∣ u+1) (hs : 11*(c+r+t) = 5*g) :
    Data p (7*g) (r+4*g) (t+4*g) (7*(g-2*(c+r+t))) ∧
    (7*(g-2*(c+r+t))) ∣ 7*g ∧ 2*(7*g) < p ∧ Inverse.Hit p := by
  obtain ⟨v,hv⟩ := hu7
  have hlow : 6 ≤ u := by omega
  obtain ⟨hr,hr',ht,ht',he,_⟩ := hf
  have hp : 2*(7*g) < p := by
    have := Nat.mul_le_mul_left (4*g) hlow
    linarith
  have hk : 7*(7*(g-2*(c+r+t))) = c+r+t+4*g := by omega
  have hf' : Data p (7*g) (r+4*g) (t+4*g) (7*(g-2*(c+r+t))) := by
    refine ⟨by omega,by omega,by omega,by omega,?_,v,?_⟩
    · linarith only [he,congrArg (g * ·) hk]
    · linarith only [hu,congrArg (4*g * ·) hv]
  have hd : (7*(g-2*(c+r+t))) ∣ 7*g := ⟨11,by omega⟩
  exact ⟨hf',hd,hp,_,_,_,_,by omega,hp,hf',Or.inl hd⟩

theorem seven_iff (hm : Mordell p) (hg : 0 < g) (hf : Data p g r t c)
    (hu : r+p = 4*g*u) :
    Above p g 7 ↔ 7 ∣ u+1 ∧ 11*(c+r+t) = 5*g := by
  constructor
  · rintro ⟨s,e,a,hs,he,ha,hd,hprod⟩
    obtain ⟨es,_,_,hh⟩ := seven_forced hm hg hf hs he ha hd hprod
    obtain ⟨k,hk⟩ := hd
    refine ⟨⟨k,?_⟩,hh⟩
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [es,hu,hk]
  · rintro ⟨h7,hh⟩
    obtain ⟨hh',hd,_⟩ := seven_hit hg hf hu h7 hh
    obtain ⟨hr,_,ht,_⟩ := hf
    exact ⟨_,_,_,by omega,by omega,hd,hh'.2.2.2.2.2,hh'.2.2.2.2.1⟩

/-- The seventh multiple can change both residues. The base row
fails the direct divisibility test. -/
theorem example_seven :
    Data 1630671121 16093 383 6891 41 ∧ ¬ 41 ∣ 16093 ∧
    Data 1630671121 112651 64755 71263 10241 ∧ 10241 ∣ 112651 ∧
    2*112651 < 1630671121 ∧ Inverse.Hit 1630671121 := by
  have h : Data 1630671121 16093 383 6891 41 := by unfold Data; decide
  exact ⟨h,by decide,seven_hit (u:=25332) (by decide) h (by decide) (by decide) (by decide)⟩

end ESC.Change
