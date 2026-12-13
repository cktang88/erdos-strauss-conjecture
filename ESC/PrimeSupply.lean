module

public import ESC.GlobalMark
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! An elementary height estimate for labels meeting an integer
on all but a factor of their modulus. -/
namespace ESC.PrimeSupply

variable {x y z d L B C : ℕ}

theorem largest (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < d)
    (hB : 0 < B) (e : 4*x*y*z*d = L*x+B*y+C*z)
    (hb : B*y ≤ L*x) (hc : C*z ≤ L*x) :
    x*y*z*d ≤ (B+C)*L^2 := by
  have h : y*z*d ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ hx
    nlinarith only [e,hb,hc,Nat.zero_le (L*x)]
  have hi : L+1 ≤ 4*y*z*d := by
    have h' : L*x < 4*y*z*d*x := by
      nlinarith only [e, Nat.mul_pos hB hy, Nat.zero_le (C*z)]
    exact Nat.lt_of_mul_lt_mul_right h'
  have h₁ : x ≤ B*y+C*z := by
    have h' := Nat.mul_le_mul_right x hi
    nlinarith only [e,h']
  have h₂ : x ≤ (B+C)*L := by
    apply h₁.trans
    rw [add_mul]
    have hyv : y ≤ L := le_trans (Nat.le_mul_of_pos_right _ hz)
      (le_trans (Nat.le_mul_of_pos_right _ hd) h)
    have hzv : z ≤ L := le_trans (Nat.le_mul_of_pos_left _ hy)
      (le_trans (Nat.le_mul_of_pos_right _ hd) h)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hyv) (Nat.mul_le_mul_left _ hzv)
  rw [show x*y*z*d=x*(y*z*d) by ring, sq L, ← mul_assoc (B+C)]
  exact Nat.mul_le_mul h₂ h

theorem height (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < d)
    (hB : 0 < B) (hC : 0 < C) (e : 4*x*y*z*d = L*x+B*y+C*z) :
    x*y*z*d ≤ (B+C)*L^2+(C+L)*B^2+(B+L)*C^2 := by
  rcases le_total (B*y) (C*z) with hh|hh
  · rcases le_total (C*z) (L*x) with h|h
    · exact le_trans (largest hx hy hz hd hB e (hh.trans h) h) (by omega)
    have h' := largest hz hy hx hd hB (L:=C) (C:=L)
      (by nlinarith only [e]) hh h
    rw [show x*y*z*d=z*y*x*d by ring]
    omega
  · rcases le_total (B*y) (L*x) with h|h
    · exact le_trans (largest hx hy hz hd hB e h (hh.trans h)) (by omega)
    have h' := largest hy hz hx hd hC (L:=B) (C:=L)
      (by nlinarith only [e]) hh h
    rw [show x*y*z*d=y*z*x*d by ring]
    omega

end ESC.PrimeSupply
