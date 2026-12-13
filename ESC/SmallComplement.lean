module

public import ESC.Numerator
public import ESC.SharedLabel
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! One prime can be dropped from the diagonal test by sign transfer. -/
namespace ESC.SmallComplement

open scoped NumberTheorySymbols
variable {p q s W k l : ℕ}

theorem symbol (hp : p.Prime) (hm : p%4=1) (hs : 0 < s) (hl : s < p)
    (row : p+s=4*q*W) (hn : J(q | p) = -1) (norm : s ∣ p^2+4*q*k) :
    J(k | s) = 1 := by
  have hr : SharedLabel.Row p s (q*W) :=
    ⟨hs,.inr ⟨by rw [row,mul_assoc],hl⟩⟩
  have hq := hr.transfer hm (Nat.dvd_mul_right q W)
  have h4 : s%4=3 := by rw [mul_assoc] at row; omega
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have he : J(-(4*(q:ℤ)*k) | s) = J((p:ℤ)^2 | s) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast norm
  have hc : (p:ℤ).gcd s=1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.coprime_of_lt_prime hs.ne' hl hp
  rw [jacobiSym.sq_one' hc,jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four h4,
    jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four ho,hq,hn] at he
  simpa using he

theorem small (hm : p%24=1) (row : p+s=4*q*W) (h : l=2 ∨ l=3)
    (hq : ¬ l ∣ q) (hj : J(l | s) = 1) : l ∣ W := by
  rw [mul_assoc] at row
  have h4 : s%4=3 := by omega
  rcases h with rfl|rfl
  · rw [Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_eq_if_mod_eight] at hj
    have h8 : s%8=7 := by split_ifs at hj <;> omega
    exact (Nat.prime_two.dvd_mul.mp (show 2 ∣ q*W by omega)).resolve_left hq
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four (by decide) h4,
      ← jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq s 3))] at hj
    have h3 : s%3=2 := by
      by_contra hh
      rcases (show s%3=0 ∨ s%3=1 by omega) with he|he <;> rw [he] at hj <;> norm_num at hj
    exact (Nat.prime_three.dvd_mul.mp (show 3 ∣ q*W by omega)).resolve_left hq

/-- The residual factor k can be any positive-character divisor of W².
The missing factor l must occur in k*l exactly once. -/
theorem solve (hp : p.Prime) (hm : p%24=1) (hs : 0 < s) (hl : s < p)
    (hq : 0 < q) (hn : J(q | p) = -1) (row : p+s=4*q*W)
    (h : l=2 ∨ l=3) (hql : ¬ l ∣ q) (hkl : ¬ l ∣ k)
    (hk : J(k | p)=1) (hd : k ∣ W^2) (norm : s ∣ p^2+4*q*(k*l)) : Sol p := by
  have h4 : p%4=1 := by omega
  have hr : SharedLabel.Row p s (q*W) :=
    ⟨hs,.inr ⟨by rw [row,mul_assoc],hl⟩⟩
  have ht : J(k | s) = J(k | p) := by
    rw [sq] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,
      hr.transfer h4 (ha.trans (Nat.dvd_mul_left W q)),
      hr.transfer h4 (hb.trans (Nat.dvd_mul_left W q))]
  have hj := symbol hp h4 hs hl row hn norm
  rw [Nat.cast_mul,jacobiSym.mul_left,ht,hk,one_mul] at hj
  have hw := small hm row h hql hj
  have co : l.Coprime k :=
    (show l.Prime by rcases h with rfl|rfl <;> decide).coprime_iff_not_dvd.mpr hkl
  have hc : p.Coprime (4*q) := by
    apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_right (4*q) W)
    rw [← row,Nat.coprime_self_add_right]
    exact Nat.coprime_of_lt_prime hs.ne' hl hp
  exact Numerator.Three.scale hq ((Numerator.criterion hp hc).mpr
    ⟨W,s,k*l,row,co.symm.mul_dvd_of_dvd_of_dvd hd (hw.trans (dvd_pow_self _ (by decide))),norm⟩)

end ESC.SmallComplement
