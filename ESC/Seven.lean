module

public import ESC.Periods

@[expose] public section

/-! The eight-unit saving holds throughout the Mordell range t ≥ 19.
The extra local obstruction at t = 23 uses the residue of p modulo 7. -/

namespace ESC.Seven
open ESC.Leaves ESC.Unitary

variable {p t a d v r : ℕ}

/-- At a = 2 the Mordell input forces t ≡ 7 mod 8. The first possible
offset 23 cannot have v = 21, as that would give p ≡ 3 mod 7. -/
theorem multiplier (ht : 19 ≤ t) (hm : Mordell p) (hr : Root p t a d)
    (he : p*t+1 = 4*d*a*v) : 8*d < p ∨ (31 ≤ t ∧ 82*d < 11*p) := by
  have hd := hr.lower
  have ha := hr.nonunit
  have hs := (root_iff he).mp hr.congruence
  have hv := Nat.le_of_dvd (by omega : 0 < a+v) hs
  have hvd := Nat.mul_le_mul_left d hv
  by_cases ha4 : 4 ≤ a
  · left
    have := Nat.mul_le_mul_right d (show 8 ≤ 2*a by omega)
    exact lt_of_le_of_lt this hr.product
  rcases show a = 3 ∨ a = 2 by omega with h|h <;> subst a
  · left
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    linarith only [he,hvd,hd,Nat.mul_le_mul_left d ht]
  have ho : p%8 = 1 := by simp [Mordell] at hm; omega
  have ht8 : t%8 = 7 := by
    have h8 : 8 ∣ p*t+1 := ⟨d*v, by rw [he]; ring⟩
    have hh := Nat.dvd_iff_mod_eq_zero.mp h8
    rw [Nat.add_mod, Nat.mul_mod, ho, one_mul] at hh
    omega
  by_cases h31 : 31 ≤ t
  · refine .inr ⟨h31, ?_⟩
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    linarith only [he,hvd,hd,Nat.mul_le_mul_left d h31]
  left
  have ht23 : t = 23 := by omega
  subst t
  have hv21 : v ≠ 21 := by
    intro hv'
    subst v
    have hp : p%7 ≠ 3 := by simp [Mordell] at hm; omega
    omega
  have hv44 : 44 ≤ v := by omega
  linarith only [he,hd,Nat.mul_le_mul_left d hv44]

private theorem largeFactor (ht : 19 ≤ t) (hp : p%8 = 1) (hr : Root p t a d)
    (hav : a < v) (he : p*t+1 = 4*d*a*v) (hpr : r.Prime) (hvr : r ∣ v) :
    44*(t+8)*r^2 < t*p^2 := by
  obtain ⟨s,hlt,hst⟩ := hr.other
  have ht4 := hr.residue
  have hl := hr.lower
  have hn := hr.nonunit
  have hv := Nat.le_of_dvd (by omega : 0 < v) hvr
  have hs : s%4 = 3 := by
    have h4 : (t*s)%4 = 1 := by
      have : 4 ∣ 4*d*a^2 := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
      omega
    rw [Nat.mul_mod,ht4] at h4
    omega
  by_cases h9 : t+9 ≤ s
  · have h0 := Periods.gap (w:=8) hr he hst (by omega) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hl))
      (Nat.pow_le_pow_left hv 2)) h0
  by_cases h8 : s = t+8
  · have h0 := Periods.gap (w:=7) hr he hst (by omega) (by omega)
    have h11 : d ≠ 11 := by
      intro h
      subst d s
      have heq : (t+4)^2 = 11*(4*a^2+1)+6 := by linarith only [hst]
      have hbad : ∀ z : Fin 11, z.val^2%11 ≠ 6 := by decide
      apply hbad ⟨(t+4)%11, Nat.mod_lt _ (by decide)⟩
      change ((t+4)%11)^2%11 = 6
      rw [← Nat.pow_mod,heq]
      omega
    have h1 : 44*(t+8) ≤ 4*d*(t+7) := by
      have := Nat.mul_le_mul_right (t+7) (show 12 ≤ d by omega)
      linarith
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hv 2)) h0
  have h0 := Periods.gap (w:=3) hr he hst (by omega) (by omega)
  rw [show s = t+4 by omega] at hst
  have h12 : d ≠ 12 := by
    intro h
    subst d
    have h4 : (t*(t+4))%8 = 1 := by
      have : 8 ∣ 4*12*a^2 := dvd_mul_of_dvd_left (by decide) _
      omega
    rw [Nat.mul_mod,Nat.add_mod t] at h4
    rcases show t%8 = 3 ∨ t%8 = 7 by omega with h|h <;> rw [h] at h4 <;> norm_num at h4
  have h13 : d ≠ 13 := by
    intro h
    subst d
    have heq : (t+2)^2 = 13*(4*a^2)+5 := by linarith only [hst]
    have hbad : ∀ z : Fin 13, z.val^2%13 ≠ 5 := by decide
    apply hbad ⟨(t+2)%13, Nat.mod_lt _ (by decide)⟩
    change ((t+2)%13)^2%13 = 5
    rw [← Nat.pow_mod,heq]
    omega
  by_cases h11 : d = 11
  · subst d
    obtain ⟨k,hk⟩ := Periods.even_last hp ht4 hst he
    have hv2 : 2*r ≤ v := by
      rw [hk] at hvr
      rcases hpr.dvd_mul.mp hvr with hr2|hrk
      · have := Nat.le_of_dvd (by decide : 0<2) hr2
        omega
      · have := Nat.le_of_dvd (by omega : 0<k) hrk
        omega
    have hh := Nat.mul_le_mul_left (44*(t+3)) (Nat.pow_le_pow_left hv2 2)
    linarith only [hh,h0,Nat.mul_le_mul_right (r^2) ht,Nat.zero_le (r^2)]
  · have h1 : 44*(t+8) ≤ 4*d*(t+3) := by
      have := Nat.mul_le_mul_right (t+3) (show 14 ≤ d by omega)
      linarith
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hv 2)) h0

/-- Every prime divisor of a primitive Mordell row K = (pt+1)/4
satisfies the stronger cutoff from the first offset t ≥ 19 onward. -/
theorem small8 (ht : 19 ≤ t) (hm : Mordell p) (hh : Unitary.HitAt p t)
    (hpr : r.Prime) (hrd : 4*r ∣ p*t+1) : 44*(t+8)*r^2 < t*p^2 := by
  obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
  rw [he, mul_assoc 4 d a, mul_assoc 4 (d*a) v] at hrd
  have hdv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hrd
  have hl := hr.lower
  have hn := hr.nonunit
  have aux (h : 8*r < p) : 44*(t+8)*r^2 < t*p^2 := by
    have hh := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) (show 0 < t by omega)
    linarith only [hh,Nat.mul_le_mul_right (r^2) ht,Nat.zero_le (r^2)]
  rcases hpr.dvd_mul.mp hdv with hda|hvr
  · rcases hpr.dvd_mul.mp hda with hrd|hra
    · have hle := Nat.le_of_dvd (by omega : 0 < d) hrd
      rcases multiplier ht hm hr he with h|⟨h31,h⟩
      · exact aux (by omega)
      have h1 : 82*r < 11*p := by omega
      have h2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)) (show 0 < t by omega)
      linarith only [h2,Nat.mul_le_mul_right (r^2) h31,Nat.zero_le (r^2)]
    · have := Nat.le_of_dvd (by omega : 0 < a) hra
      have := Nat.mul_le_mul_left (2*a) hl
      have := hr.product
      exact aux (by omega)
  · have hp : p%8 = 1 := by simp [Mordell] at hm; omega
    exact largeFactor ht hp hr hav he hpr hvr

/-- The integer saving 8 is optimal for Mordell hits. This statement
does not require the input to satisfy the stronger Core conditions. -/
theorem sharp : Nat.Prime 218761 ∧ Mordell 218761 ∧ Unitary.HitAt 218761 31 ∧
    Nat.Prime 29231 ∧ 4*29231 ∣ (218761*31+1 : ℕ) ∧
    ¬ (44*(31+9)*29231^2 < 31*218761^2 : Prop) := by
  refine ⟨by norm_num, by simp [Mordell], ?_, by norm_num, by decide, by decide⟩
  refine ⟨2,29231,29,?_,by decide,by decide,by decide⟩
  exact ⟨by decide,by norm_num,by decide,by decide,by decide,by decide,by decide⟩

end ESC.Seven
