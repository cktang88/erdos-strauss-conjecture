module

public import ESC.AllParity
public import ESC.NormSwitch

@[expose] public section

/-! Transfer through an actual divisor shared by two norms. -/
namespace ESC.ParityMove
open scoped NumberTheorySymbols

variable {p d r H s h : ℕ}

/-- The old index squares to 3 on the retained divisor. -/
theorem share (hs : s ∣ p^2+4*d*r^2) (hr : r^2 ≡ 3 [MOD s]) :
    s ∣ p^2+4*(3*d)*1^2 := by
  apply Nat.modEq_zero_iff_dvd.mp
  rw [show p^2+4*(3*d)*1^2 = p^2+4*d*3 by ring]
  exact (((hr.symm.mul_left (4*d)).add_left (p^2))).trans
    (Nat.modEq_zero_iff_dvd.mpr hs)

/-- The new factor 3 in the modulus costs no additional residue condition. -/
theorem lift_three (hp : p%12=1) (hd : (3:ℕ).Coprime (4*d))
    (hs : s ∣ p^2+4*d*r^2) (hr : r^2 ≡ 3 [MOD s]) (ht : 4*d ∣ s+p) :
    4*(3*d)*1 ∣ s+p := by
  have h4 : s%4=3 := by
    have := dvd_trans (Nat.dvd_mul_right _ _) ht
    omega
  have h3 : s%3 ≠ 0 := by
    intro h
    have hz := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) (share hs hr))
    rw [show p^2+4*(3*d)*1^2 = p^2+3*(4*d) by ring,Nat.add_mul_mod_self_left,
      Nat.pow_mod,show p%3=1 by omega] at hz
    contradiction
  have h1 : s%3 ≠ 1 := by
    intro h
    have he : J((r:ℤ)^2 | s) = J((3:ℕ) | s) := by
      apply jacobiSym.mod_left'
      exact_mod_cast (show r^2%s=3%s from hr)
    have hc : J(s | 3) = 1 := by
      rw [← jacobiSym.one_left 3]
      apply jacobiSym.mod_left'
      exact_mod_cast (show s%3=1%3 from h)
    rw [jacobiSym.pow_left,jacobiSym.quadratic_reciprocity_three_mod_four
      (by decide : (3:ℕ)%4=3) h4,hc] at he
    linarith only [he,sq_nonneg (J(r | s))]
  rw [show 4*(3*d)*1 = 3*(4*d) by ring]
  exact hd.mul_dvd_of_dvd_of_dvd (by omega) ht

def blocked (d : ℕ) : Finset ℕ :=
  (Finset.range (4*d)).filter (fun x => x%4=3 ∧ J(d | x) = -1)

def support (d H : ℕ) : Finset ℕ :=
  (H.divisors.filter (fun x => x%4=3)).image (fun x => x%(4*d))

theorem subset (hd : 0 < d) (hc : p.Coprime (4*d*r))
    (hH : H ∣ p^2+4*d*r^2) : support d H ⊆ blocked d := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h,h4⟩ := Finset.mem_filter.mp hs
  have hs' := (Nat.mem_divisors.mp h).1.trans hH
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have hps : (p : ℤ).gcd s = 1 := by
    rw [Int.gcd_natCast_natCast]
    apply Nat.Coprime.of_dvd_right hs'
    rw [pow_two,Nat.coprime_mul_left_add_right,pow_two,← mul_assoc]
    exact hc.mul_right (hc.of_dvd_right (Nat.dvd_mul_left _ _))
  have e : J(4*(d:ℤ)*r^2 | s) = J(-((p:ℤ)^2) | s) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add,add_comm]
    exact_mod_cast hs'
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four ho,
    jacobiSym.pow_left,jacobiSym.neg _ ho,jacobiSym.sq_one' hps,
    ZMod.χ₄_nat_three_mod_four h4] at e
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩
  · rwa [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..)]
  · rw [← jacobiSym.mod_right' d ho]
    rcases jacobiSym.trichotomy r s with he|he|he <;> rw [he] at e <;> linarith

/-- An old shared cofactor filling the available classes forces odd support in
the new norm without inspecting the new quotient. -/
theorem move (hp12 : p%12=1) (hd : 0 < d)
    (hc : (3:ℕ).Coprime (4*d)) (hj : J(d | p) = -1)
    (hcop : p.Coprime (4*d*r)) (hH : H ∣ p^2+4*d*r^2)
    (hr : r^2 ≡ 3 [MOD H]) (hfull : (blocked d).card ≤ (support d H).card) :
    ∃ s : ℕ, s ∣ p^2+4*(3*d)*1^2 ∧ 4*(3*d)*1 ∣ s+p := by
  have eq := Finset.eq_of_subset_of_card_le (subset hd hcop hH) hfull
  let t := 4*d-p%(4*d)
  have ht : 4*d ∣ t+p := by
    have := Nat.mod_lt p (show 0 < 4*d by positivity)
    exact ⟨1+p/(4*d),by rw [mul_add,mul_one]; unfold t; have := Nat.mod_add_div p (4*d);omega⟩
  have ht4 : t%4=3 := by
    have := dvd_trans (Nat.dvd_mul_right _ _) ht
    omega
  have hlt : t < 4*d := by
    have hh := Nat.mod_mod_of_dvd p (Nat.dvd_mul_right 4 d)
    unfold t
    omega
  have hg : t ∈ support d H := by
    rw [eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,ht4,?_⟩
    exact (sign_flip_modulus (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) hd ht).trans hj
  obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hg
  have hs' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
  have hsD : 4*d ∣ s+p := Nat.modEq_zero_iff_dvd.mp
    (((show s ≡ t [MOD 4*d] by exact he.trans (Nat.mod_eq_of_lt hlt).symm).add_right p).trans
      (Nat.modEq_zero_iff_dvd.mpr ht))
  exact ⟨s,share (hs'.trans hH) (hr.of_dvd hs'),
    lift_three hp12 hc (hs'.trans hH) (hr.of_dvd hs') hsD⟩

/-- An old row with modulus just below p must miss. -/
theorem miss (hp : p.Prime) (ho : p%4=1) (hd : 0 < d) (hr : 0 < r)
    (hh : 0 < h) (he : p = 4*d*r+h) (hl : (16*d+1)*h^2 + 2*h < p) :
    ¬ ∃ s : ℕ, s ∣ p^2+4*d*r^2 ∧ 4*d*r ∣ s+p := by
  have hc := Nat.coprime_of_lt_prime (show 4*d*r ≠ 0 by positivity) (by omega) hp
  intro H
  obtain ⟨s,hs,hsp,hw,a,ha⟩ := NormSwitch.short ho hc hd hr H
  have h₀ : 3*h < p := by
    nlinarith only [hl,Nat.le_mul_of_pos_left (h^2) (show 0 < 16*d+1 by positivity),
      Nat.le_self_pow (by decide : 2 ≠ 0) h]
  have ha' : a = 2 := by
    rcases lt_trichotomy a 2 with h|h|h
    · have hh := Nat.mul_le_mul_left (4*d*r) (show a ≤ 1 by omega)
      omega
    · exact h
    · have hh := Nat.mul_le_mul_left (4*d*r) (show 3 ≤ a by omega)
      omega
  rw [ha'] at ha
  have hm : p ≡ 2*h [MOD s] := by
    rw [show p = 2*h+s by omega]
    exact Nat.add_mod_right ..
  have hn : 4*d*r ≡ h [MOD s] := by
    rw [show 4*d*r = h+s by omega]
    exact Nat.add_mod_right ..
  have hi : s ∣ (16*d+1)*h^2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [show (16*d+1)*h^2 = 4*d*(2*h)^2 + h^2 by ring]
    apply (((hm.symm.pow 2).mul_left (4*d)).add (hn.symm.pow 2)).trans
    rw [show 4*d*p^2+(4*d*r)^2 = 4*d*(p^2+4*d*r^2) by ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw _)
  exact Nat.not_dvd_of_pos_of_lt (by positivity) (by omega) hi

/-- A forced change from even to odd support. The shared divisor H is
checked on the old row only. -/
theorem flip (hp : p.Prime) (hp12 : p%12=1) (hd : 0 < d)
    (hc : (3:ℕ).Coprime (4*d)) (hj : J(d | p) = -1)
    (hod : Odd d) (hor : Odd r) (hr : 0 < r) (hh : 0 < h)
    (he : p = 4*d*r+h) (hl : (16*d+1)*h^2 + 2*h < p)
    (hH : H ∣ p^2+4*d*r^2) (hsq : r^2 ≡ 3 [MOD H])
    (hfull : (blocked d).card ≤ (support d H).card) :
    ¬ Odd (AllParity.kept p 4 (d*r) r).card ∧
    Odd (AllParity.kept p 4 (3*d) 1).card := by
  have hcop := Nat.coprime_of_lt_prime (show 4*d*r ≠ 0 by positivity) (by omega) hp
  have hl' : 4*(3*d)<p := by
    have hx := Nat.le_mul_of_pos_right (16*d+1) (show 0<h^2 by positivity)
    omega
  have hcop' := Nat.coprime_of_lt_prime (show 4*(3*d) ≠ 0 by positivity) hl' hp
  rw [AllParity.exact hp.pos (by decide) (hod.mul hor) (by rwa [← mul_assoc]),
    AllParity.exact hp.pos (by decide) ((show Odd 3 by decide).mul hod) hcop']
  constructor
  · rw [show 4*(d*r)*r=4*d*r^2 by ring,← mul_assoc]
    exact miss hp (by omega) hd hr hh he hl
  · simpa only [one_pow,mul_one] using move hp12 hd hc hj hcop hH hsq hfull

/-- In the residual case the forced match provides a compatible ordered pair. -/
theorem ordered (hp : Leaves.Core p) (hn : ¬ Leaves.First p) (hp12 : p%12=1)
    (hd : 0 < d) (hc : (3:ℕ).Coprime (4*d)) (hj : J(d | p) = -1)
    (hcop : p.Coprime (4*d*r)) (hH : H ∣ p^2+4*d*r^2) (hr : r^2 ≡ 3 [MOD H])
    (hfull : (blocked d).card ≤ (support d H).card) : ∃ t, Unitary.HitAt p t := by
  obtain ⟨s,hs,he⟩ := move hp12 hd hc hj hcop hH hr hfull
  have h3 : p.Coprime 3 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, show p%3=1 by omega]
    decide
  have h' : p.Coprime (4*(3*d)*1) := by
    rw [show 4*(3*d)*1 = 3*(4*d) by ring]
    exact h3.mul_right (hcop.of_dvd_right (Nat.dvd_mul_right ..))
  obtain ⟨t,ht⟩ := NormDivisor.opposite h' (by positivity) (by decide) hs he
  exact ⟨t,(Unitary.iff_opposite hp hn).mpr ht⟩

end ESC.ParityMove
