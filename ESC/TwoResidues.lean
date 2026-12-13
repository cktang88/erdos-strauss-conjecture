module

public import ESC.ReflectMark
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! In a fixed reciprocal row, both orientations reduce to positive
divisors at most W in two prescribed residue classes. -/
namespace ESC.TwoResidues
open scoped NumberTheorySymbols

variable {p A W s b k C r : ℕ}

def Trial (W s b : ℕ) : Prop :=
  ∃ j : Fin (W/s+1), let d := s*j.val + (s-b%s)
                     d ≤ W ∧ d ∣ W^2

instance (W s b : ℕ) : Decidable (Trial W s b) := by unfold Trial; infer_instance

theorem trial_iff (hs : 0 < s) (hw : 0 < W) :
    Trial W s b ↔ ∃ d : ℕ, d ≤ W ∧ d ∣ W^2 ∧ s ∣ d+b := by
  have ht := Nat.mod_lt b hs
  have hb := Nat.mod_add_div b s
  constructor
  · rintro ⟨j,hj,hd⟩
    refine ⟨_,hj,hd,j.val+1+b/s,?_⟩
    rw [mul_add,mul_add,mul_one]
    omega
  rintro ⟨d,h₁,h₂,m,h₃⟩
  have hd := Nat.pos_of_dvd_of_pos h₂ (by positivity)
  have hm : b/s < m := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm]; omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  have he : d = s*j + (s-b%s) := by
    rw [hj,mul_add,Nat.mul_succ] at h₃
    omega
  have hle : j ≤ W/s := (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm];omega)
  exact ⟨⟨j,by omega⟩,by change s*j + (s-b%s) ≤ W ∧ _; rw [← he];exact ⟨h₁,h₂⟩⟩

/-- k is the positive inverse of −p modulo A. -/
theorem inverse (hs : 0 < s) (hc : s.Coprime A)
    (hr : p+s=A*W) (hk : p*k+1=A*C) :
    s ∣ r+(C+(s-1)*k*W) ↔ s ∣ A*r+1 := by
  have h : A*(r+(C+(s-1)*k*W)) = A*r+1+s*(k*(p+(s-1))) := by
    linear_combination -hk - (s-1)*k*hr + p*k*(Nat.sub_add_cancel hs)
  constructor
  · intro hd
    have he := dvd_mul_of_dvd_right hd A
    rw [h] at he
    exact (Nat.dvd_add_left (dvd_refl _ |>.mul_right _)).mp he
  intro hd
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_add hd (Nat.dvd_mul_right ..)

theorem flip (hr : p+s=A*W) (hc : s.Coprime W)
    {v : ℕ} (he : W^2=r*v) : s ∣ v+p*W ↔ s ∣ A*r+1 := by
  have h : v*(A*r+1) = v+p*W+s*W := by
    rw [show v*(A*r+1)=v+A*(r*v) by ring,← he,show v+A*W^2=v+A*W*W by ring,← hr]
    ring
  rw [← Nat.dvd_add_left (Nat.dvd_mul_right s W),← h]
  exact ((hc.pow_right 2).of_dvd_right (show v ∣ W^2 from ⟨r,by rw [he,mul_comm]⟩)).dvd_mul_left

/-- A row needs at most two progressions with floor(W/s)+1 terms each. -/
theorem row (hp : p.Prime) (hs : 0 < s) (hl : s < p)
    (hr : p+s=A*W) (hk : p*k+1=A*C) :
    (∃ r : ℕ, r ∣ W^2 ∧ s ∣ A*r+1) ↔
      Trial W s (C+(s-1)*k*W) ∨ Trial W s (p*W) := by
  have hw : 0 < W := Nat.pos_of_mul_pos_left (by omega : 0 < A*W)
  have co : s.Coprime (A*W) := by
    rw [← hr,add_comm,Nat.coprime_self_add_right]
    exact (Nat.coprime_of_lt_prime hs.ne' hl hp).symm
  have ca := co.of_dvd_right (Nat.dvd_mul_right A W)
  have cw := co.of_dvd_right (Nat.dvd_mul_left W A)
  rw [trial_iff hs hw,trial_iff hs hw]
  constructor
  · rintro ⟨r,⟨v,he⟩,hd⟩
    rcases le_total r W with h|h
    · exact .inl ⟨r,h,⟨v,he⟩,(inverse hs ca hr hk).mpr hd⟩
    have hv : v ≤ W := by
      apply Nat.le_of_mul_le_mul_left _ hw
      rw [← pow_two]
      exact (Nat.mul_le_mul_right v h).trans (by rw [he])
    exact .inr ⟨v,hv,⟨r,by rwa [mul_comm v]⟩,(flip hr cw he).mpr hd⟩
  rintro (⟨r,_,hd,hm⟩|⟨v,_,⟨r,he⟩,hm⟩)
  · exact ⟨r,hd,(inverse hs ca hr hk).mp hm⟩
  exact ⟨r,⟨v,by rwa [mul_comm r]⟩,(flip hr cw (he.trans (mul_comm ..))).mp hm⟩

/- At 120121 every short one-copy row for the least nonresidue misses.
Both primitive root choices from NormRotation give successful replacements. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16000 in
theorem replace120121 :
    Nat.Prime 120121 ∧ J(19 | 120121) = -1 ∧
    (∀ j : ℕ, 0 < j → j < 19 → J(j | 120121) = 1) ∧
    (¬ ∃ W s r : ℕ, 120121+s=4*19*W ∧ s<120121 ∧ r ∣ W^2 ∧ s ∣ 4*(19*r)+1) ∧
    120121 ∣ 27424^2+5*19^2 ∧ 120121 ∣ 92697^2+5*19^2 ∧
    23 ∣ 2*19+27424 ∧ 37 ∣ 2*19+3*92697 ∧
    J(23 | 120121) = -1 ∧ J(37 | 120121) = -1 ∧
    ReflectMark.Reflected 30030 23 1 ∧ ReflectMark.Reflected 30030 37 1 ∧ Sol 120121 := by
  have hp : Nat.Prime 120121 := by norm_num
  have hx : ReflectMark.Reflected 30030 23 1 := ⟨1306,31,1,by decide,by decide,by decide⟩
  refine ⟨hp,by norm_num,?_,?_,by decide,by decide,by decide,by decide,by norm_num,
    by norm_num,hx,⟨816,647,153,by decide,by decide,by decide⟩,
    ReflectMark.Reflected.solve (q:=23) (by decide) (.inl rfl) hx⟩
  · intro j hj hl
    interval_cases j <;> norm_num
  rintro ⟨W,s,r,he,hl,hd,ht⟩
  have hs : 0 < s := by omega
  have hf := (row hp hs hl he (k:=63) (C:=99574) (by decide)).mp
    ⟨r,hd,by rwa [mul_assoc]⟩
  have table : ∀ i : Fin 1581,
      let w := i.val+1581
      let t := 76*w-120121
      ¬ (Trial w t (99574+(t-1)*63*w) ∨ Trial w t (120121*w)) := by decide +kernel
  have hn := table ⟨W-1581,by omega⟩
  dsimp only at hn
  rw [show W-1581+1581=W by omega,show 76*W-120121=s by omega] at hn
  exact hn hf

end ESC.TwoResidues
