module

public import ESC.Squarefree
public import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

namespace ESC
open scoped NumberTheorySymbols

private theorem residual_2689 : ThirdResidual 2689 := by
  apply (thirdResidual_iff_no_small_offset (by decide)).mpr
  rintro t ht ht' ⟨x,y,z,he,_,hy,hz,eq⟩
  have hs := (testFirst_iff (by norm_num : Nat.Prime 2689) (by decide) (by decide)
    (show 2689 < 4*x by omega) (by omega)).mpr ⟨y,z,hy,hz,eq⟩
  have h : x = 673 ∨ x = 674 ∨ x = 675 := by omega
  rcases h with rfl | rfl | rfl <;> revert hs <;> decide +kernel

/-- Even scanning *all* feasible a and s cannot make the least nonresidue
serve as the squarefree part at this residual prime. -/
theorem least_fails_2689 :
    Nat.Prime 2689 ∧ ThirdResidual 2689 ∧
    J(13 | 2689) = -1 ∧ (∀ k : ℕ, 0 < k → k < 13 → J(k | 2689) = 1) ∧
    (¬ ∃ a s : ℕ, 0 < a ∧ 15 ≤ s ∧ s < 2689 ∧
      s ∣ 4*a^2*13+1 ∧ 4*a*13 ∣ s+2689) ∧
    SquarefreeHit 2689 ∧ QuickII (2689/4) := by
  refine ⟨by norm_num, residual_2689, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro k hk hk'
    interval_cases k <;> norm_num
  · rintro ⟨a,s,ha,hs,ht,hdiv,⟨u,hu⟩⟩
    have hu' : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 4*a*13*u by omega)
    have hlim : a*u < 104 := by linarith
    have ha' := (Nat.le_mul_of_pos_right a hu').trans_lt hlim
    have hu'' := (Nat.le_mul_of_pos_left u ha).trans_lt hlim
    have table : ∀ i j : Fin 104,
        let t := 52*i.val*j.val-2689
        15 ≤ t → t < 2689 → ¬ t ∣ 4*i.val^2*13+1 := by decide +kernel
    have h := table ⟨a,ha'⟩ ⟨u,hu''⟩
    change let t := 52*a*u-2689; 15 ≤ t → t < 2689 → ¬ t ∣ 4*a^2*13+1 at h
    rw [show 52*a*u-2689 = s by rw [show 52*a*u = s+2689 by linarith]; omega] at h
    exact h hs ht hdiv
  · refine ⟨26,1,15,by decide,?_,by norm_num,by decide,by decide,by decide,by decide,
      by decide, by decide⟩
    decide +kernel
  · exact ⟨4,by decide,by decide,4394,.inr ⟨by decide,by decide⟩⟩

end ESC
