module

public import ESC.NormReroute
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! Correct a norm divisor at an extra modulus by changing the offset.
The new offset need not be short and q may share factors with v. -/
namespace ESC.NormOrientation
open scoped NumberTheorySymbols
variable {p q s r W v N A B : ℕ}

/-- If a prime factor has already been spent, remove it. At the second
modulus its inverse gives the same change as multiplying by it. -/
theorem change (hr : r.Prime) (hd : r ∣ N) (hs : s ∣ N)
    (ha : r ≡ 1 [MOD A]) (hb : r*r ≡ 1 [MOD B]) :
    ∃ t : ℕ, t ∣ N ∧ t ≡ s [MOD A] ∧ t ≡ s*r [MOD B] := by
  by_cases h : r ∣ s
  · obtain ⟨t,ht⟩ := h
    rw [ht] at hs ⊢
    refine ⟨t,(Nat.dvd_mul_left ..).trans hs,?_,?_⟩
    · simpa using (ha.mul_right t).symm
    simpa [mul_assoc,mul_comm,mul_left_comm] using (hb.mul_left t).symm
  obtain ⟨u,hu⟩ := hs
  rw [hu] at hd ⊢
  refine ⟨s*r,Nat.mul_dvd_mul_left _ ((hr.dvd_mul.mp hd).resolve_left h),?_,.refl _⟩
  simpa using ha.mul_left s

theorem finish (hp : p.Prime) (hm : p%4=1) (hs : s ∣ p^2+4*q*v)
    (ha : 4*q ∣ p+s) (hb : 4*v ∣ p+s) : Sol p := by
  obtain ⟨W,hw⟩ := ha
  rw [mul_assoc] at hw
  rw [hw] at hb
  have hv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hb
  have hc : p.Coprime 4 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hm]
    decide
  rw [mul_assoc] at hs
  have hh : q*v ∣ (q*W)^2 := by
    rw [sq];exact Nat.mul_dvd_mul (Nat.dvd_mul_right ..) hv
  exact Numerator.Three.scale (q:=1) (by decide)
    (by rw [mul_one];exact (Numerator.criterion hp hc).mpr ⟨_,s,_,hw,hh,hs⟩)

theorem force (hp : p.Prime) (hm : p%4=1) (hs : s ∣ p^2+4*q*v)
    (ha : 4*q ∣ p+s) (hr : r.Prime) (hd : r ∣ p^2+4*q*v)
    (hrq : r ≡ 1 [MOD 4*q]) (hrv : r*r ≡ 1 [MOD 4*v])
    (hor : 4*v ∣ p+s ∨ 4*v ∣ p+s*r) : Sol p := by
  rcases hor with h|h
  · exact finish hp hm hs ha h
  obtain ⟨t,ht,hq,hv⟩ := change hr hd hs hrq hrv
  exact finish hp hm ht (((hq.add_left p).dvd_iff dvd_rfl).mpr ha)
    (((hv.add_left p).dvd_iff dvd_rfl).mpr h)

theorem five (hp : p.Prime) (hm : p%4=1) (hp5 : p%5=1 ∨ p%5=4)
    (hs : 0 < s) (hl : s < p) (row : p+s=4*q*W) (hn : J(q | p) = -1)
    (norm : s ∣ p^2+4*q*5) (hr : r.Prime) (hd : r ∣ p^2+4*q*5)
    (hrq : r ≡ 1 [MOD 4*q]) (hr5 : r%20=9) : Sol p := by
  have h4 : s%4=3 := by rw [mul_assoc] at row;omega
  have hj := SmallComplement.symbol hp hm hs hl row hn norm
  rw [jacobiSym.mod_right' 5 (Nat.odd_iff.mpr (by omega))] at hj
  have hh : s%20=11 ∨ s%20=19 := by
    by_contra h
    rcases (show s%(4*5)=3 ∨ s%(4*5)=7 ∨ s%(4*5)=15 by omega) with he|he|he <;>
      rw [he] at hj <;> norm_num at hj
  apply force hp hm norm ⟨W,row⟩ hr hd hrq
  · change (r*r)%20=1%20
    rw [Nat.mul_mod,hr5]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,show 4*5=20 by decide,
    Nat.add_mod p (s*r),Nat.mul_mod,hr5]
  rcases hh with h|h <;> rw [h] <;> omega

theorem six (hp : p.Prime) (hm : p%24=1)
    (hs : 0 < s) (hl : s < p) (row : p+s=4*q*W) (hn : J(q | p) = -1)
    (norm : s ∣ p^2+4*q*6) (hr : r.Prime) (hd : r ∣ p^2+4*q*6)
    (hrq : r ≡ 1 [MOD 4*q]) (hr6 : r%24=5) : Sol p := by
  have hp4 : p%4=1 := by omega
  have h4 : s%4=3 := by rw [mul_assoc] at row;omega
  have hj := SmallComplement.symbol hp hp4 hs hl row hn norm
  rw [jacobiSym.mod_right' 6 (Nat.odd_iff.mpr (by omega))] at hj
  have hh : s%24=19 ∨ s%24=23 := by
    by_contra h
    rcases (show s%(4*6)=3 ∨ s%(4*6)=7 ∨ s%(4*6)=11 ∨ s%(4*6)=15 by omega)
      with he|he|he|he <;> rw [he] at hj <;> norm_num at hj
  apply force hp hp4 norm ⟨W,row⟩ hr hd hrq
  · change (r*r)%24=1%24
    rw [Nat.mul_mod,hr6]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,show 4*6=24 by decide,
    Nat.add_mod p (s*r),Nat.mul_mod,hr6]
  rcases hh with h|h <;> rw [h] <;> omega

theorem example30241 : Sol 30241 := by
  exact five (s:=4431) (q:=22) (r:=89) (W:=394)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)

theorem example171049 : Sol 171049 := by
  exact six (s:=499) (q:=13) (r:=53) (W:=3299)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)

end ESC.NormOrientation
