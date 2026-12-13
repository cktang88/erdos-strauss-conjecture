module

public import ESC.NormDivisor

@[expose] public section

/-! Arithmetic inputs to the fixed test d = 11, u = 1. -/

namespace ESC.NormEleven

open scoped NumberTheorySymbols
open Leaves

variable {p r q : ℕ}

theorem split (hp : p.Prime) (hp4 : p%4 = 1) (hq : q%4 = 3)
    (hb : 4*q < p) (hd : r ∣ p^2+4*q) : Odd r ∧ J(r | q) = 1 := by
  have ho : Odd r := by
    rw [Nat.odd_iff]
    by_contra! hh
    have h : 2 ∣ p^2+4*q := dvd_trans (by omega : 2 ∣ r) hd
    have he := Nat.dvd_iff_mod_eq_zero.mp h
    rw [Nat.add_mod,Nat.pow_mod,show p%2=1 by omega] at he
    omega
  have hc : (p:ℤ).gcd r = 1 := by
    rw [Int.gcd_natCast_natCast]
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by omega) hb
      ((Nat.dvd_add_right (dvd_pow_self _ (by decide : 2 ≠ 0))).mp (h.trans hd))
  have hj : J(-(4*(q:ℤ)) | r) = 1 := by
    rw [← jacobiSym.sq_one' hc]
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast hd
  rw [jacobiSym.neg _ ho, jacobiSym.mul_left, jacobiSym.at_four ho, one_mul] at hj
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h,one_mul,
        ← jacobiSym.quadratic_reciprocity_one_mod_four h (Nat.odd_iff.mpr (by omega))] at hj
    exact ⟨ho,hj⟩
  · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul,
        ← jacobiSym.quadratic_reciprocity_three_mod_four h hq] at hj
    exact ⟨ho,hj⟩

theorem residues (hp : p.Prime) (hp4 : p%4=1) (hb : 44 < p) (hd : r ∣ p^2+44) :
    r % 44 ∈ [1,3,5,9,15,23,25,27,31,37] := by
  obtain ⟨ho,hj⟩ := split (q:=11) hp hp4 (by decide) hb hd
  have ht := Nat.odd_iff.mp ho
  rw [jacobiSym.mod_left,← Int.natCast_emod] at hj
  have h : r%11 ∈ [1,3,4,5,9] := by
    have : r%11 ≤ 10 := by omega
    interval_cases hr : r%11 <;> norm_num at hj <;> decide
  simp at h ⊢
  omega

theorem target (h : Core p) (hn : J(11 | p) = -1) :
    p%44 = 17 ∨ p%44 = 13 := by
  have hp4 : p%4=1 := by have hm := h.mordell; simp [Mordell] at hm; omega
  have hj : J(p | 11) = -1 :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hp4 (show Odd 11 by decide)).trans hn
  have hf := h.survives.1.2
  have hd : p ∣ p*((p+11)/12) := Nat.dvd_mul_right _ _
  have hs : p%11 ∈ [1,2,3,4,5,6,9] := by
    rcases hf with hf|hf|hf|hf <;> have := hf _ hd <;> simp at this ⊢ <;> omega
  rw [jacobiSym.mod_left,← Int.natCast_emod] at hj
  simp at hs
  rcases hs with h|h|h|h|h|h|h <;> rw [h] at hj <;> norm_num at hj <;> omega

theorem strip (hm : Mordell p) : 15 ∣ p^2+44 := by
  simp [Mordell] at hm
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod]
  rcases (show p%15 = 1 ∨ p%15 = 4 by omega) with h|h <;> rw [h]

def factors (p : ℕ) := ((p^2+44)/15).primeFactorsList

theorem product (hm : Mordell p) : 15 * (factors p).prod = p^2+44 := by
  unfold factors
  have : 0 < (p^2+44)/15 := by omega
  rw [Nat.prod_primeFactorsList this.ne',Nat.mul_div_cancel' (strip hm)]

theorem data (h : Core p) (hn : J(11 | p) = -1) :
    let T := 44-p%44
    (T=27 ∨ T=31) ∧
    (∀ r ∈ factors p, Nat.Prime r) ∧
    (∀ r ∈ factors p, r%44 ∈ [1,3,5,9,15,23,25,27,31,37]) ∧
    (15 * (factors p).prod)%44 = (T*T)%44 := by
  have hm := h.mordell
  have h1 := target h hn
  have he := product hm
  have hp := h.prime.two_le
  simp [Mordell] at hm
  refine ⟨by omega,fun _ hr => Nat.prime_of_mem_primeFactorsList hr,?_,?_⟩
  · intro r hr
    apply residues h.prime (by omega) (by omega)
    rw [← he]
    exact dvd_mul_of_dvd_right (List.dvd_prod hr) _
  · rw [he,Nat.add_mod,Nat.pow_mod]
    rcases h1 with h1|h1 <;> rw [h1]

end ESC.NormEleven
