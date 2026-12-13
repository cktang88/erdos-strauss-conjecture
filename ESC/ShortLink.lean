module

public import ESC.ProjectiveTensor
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! Size restriction on a factor shared by two particular projected cells. -/
namespace ESC.ShortLink

open ProjectiveTensor

variable {p s t N Q b k : ℕ}

theorem shared (hu : 4*Q ∣ p+t) (hv : 4*Q ∣ s*p+1) (h : 1 < s*t) :
    ∃ j, 0 < j ∧ s*t = 4*j*Q+1 := by
  have hd : 4*Q ∣ s*t-1 := by
    apply (Nat.dvd_add_left hv).mp
    rw [show s*t-1+(s*p+1) = s*(p+t) by rw [mul_add]; omega]
    exact dvd_mul_of_dvd_right hu _
  obtain ⟨j,hj⟩ := hd
  exact ⟨j,Nat.pos_of_mul_pos_left (by omega : 0 < 4*Q*j),
    by rw [show 4*j*Q=4*Q*j by ring]; omega⟩

theorem bound {j : ℕ} (hs : Odd s) (hn : Odd N) (hq : 0 < Q)
    (hb : b < N) (hj : 0 < j) (he : s*t = 4*j*Q+1)
    (h : k*t=N*Q+b ∨ k*t+b=N*Q) :
    2*Q < 3*s*N := by
  have hs0 : 0 < s := by obtain ⟨_,h⟩ := hs; omega
  have hk : 2*k < s*N := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    have h1 := Nat.mul_le_mul_left (2*s) (show k*t ≤ N*Q+b by omega)
    have h2 := Nat.le_mul_of_pos_right (s*N*Q) hj
    have h3 := Nat.le_mul_of_pos_right (s*N) hq
    have h4 := Nat.mul_lt_mul_of_pos_left hb hs0
    have eq : s*(s*N*t) = s*N*(4*j*Q+1) := by rw [← he]; ring
    linarith [Nat.zero_le (s*N)]
  have hsb := Nat.mul_lt_mul_of_pos_left hb hs0
  have h0 : 4*j*k ≠ s*N := by
    obtain ⟨m,hm⟩ := hs.mul hn
    rw [mul_assoc]
    omega
  have hh : 4*j*k*Q+k = s*(k*t) := by linear_combination k*he.symm
  rcases lt_or_gt_of_ne h0 with hlt|hgt
  · have := Nat.mul_le_mul_right Q (show 4*j*k+1 ≤ s*N by omega)
    have h1 := Nat.mul_le_mul_left s (show N*Q ≤ k*t+b by omega)
    linarith
  · have := Nat.mul_le_mul_right Q (show s*N+1 ≤ 4*j*k by omega)
    have h1 := Nat.mul_le_mul_left s (show k*t ≤ N*Q+b by omega)
    linarith

theorem mixed : Sol 7257721 := by
  let x : Fin 2 → ℕ := ![1,45]
  let y : Fin 2 → ℕ := ![40,74]
  apply force (N:=37) (u:=60) (by norm_num) (by decide) x y Finset.univ
  · intro i _
    let t : Fin 2 → ℕ := ![39,119]
    let K : Fin 2 → ℕ := ![1814440,215917200]
    refine ⟨t i,K i,?_,?_,?_,?_⟩
    · unfold SharedLabel.Row
      fin_cases i <;> decide
    all_goals fin_cases i <;> decide
  · decide
  norm_num

end ESC.ShortLink
