module

public import ESC.Remaining

@[expose] public section

/-! # Comparing López's two congruence families to the Type II search -/

namespace ESC

open Transfer

/-- The positive-parameter assertion at one input in arXiv:2404.01508v3, Conjecture 1. -/
def Lopez (p : ℕ) : Prop :=
  ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
    ((4*d*n-1) ∣ p+4*d ∨ (4*d*n-1) ∣ p+n)

private theorem lopez_second {p i n : ℕ} (hi : 0 < i) :
    (4*i-1) ∣ p+4*(i*n) ↔ (4*i-1) ∣ p+n := by
  rw [show p+4*(i*n) = (4*i-1)*n+(p+n) by
    linarith only [congrArg (· * n) (show 4*i-1+1 = 4*i by omega)]]
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).symm

/-- At a fixed dual index, the extra requirement is comparability by divisibility. -/
theorem lopez_iff_comparable (M : ℕ) :
    Lopez (4*M+1) ↔ ∃ i r, 0 < i ∧ DualAt M i r ∧ (r ∣ i ∨ i ∣ r) := by
  constructor
  · rintro ⟨d,n,hd,hn,h⟩
    have hi := Nat.mul_pos hd hn
    rw [mul_assoc] at h
    rcases h with h|h
    · exact ⟨d*n,d,hi,⟨⟨d*n^2,by ring⟩,h⟩,.inl (Nat.dvd_mul_right d n)⟩
    · exact ⟨d*n,d*n*n,hi,⟨⟨d,by ring⟩,(lopez_second hi).mpr h⟩,
        .inr (Nat.dvd_mul_right _ _)⟩
  · rintro ⟨i,r,hi,⟨hr,h⟩,hc⟩
    have hp := Nat.pos_of_dvd_of_pos hr (show 0 < i^2 by positivity)
    rcases hc with ⟨n,hn⟩|⟨n,hn⟩
    · refine ⟨r,n,hp,Nat.pos_of_mul_pos_left (hn ▸ hi : 0 < r*n),.inl ?_⟩
      rwa [mul_assoc,← hn]
    · rw [hn, sq, mul_dvd_mul_iff_left hi.ne'] at hr
      obtain ⟨d,hd⟩ := hr
      refine ⟨d,n,Nat.pos_of_mul_pos_left (hd ▸ hi : 0 < n*d),
        Nat.pos_of_mul_pos_left (hn ▸ hp : 0 < i*n),.inr ?_⟩
      rw [mul_assoc,mul_comm d,← hd,← lopez_second hi,← hn]
      exact h

/-- Even if the original index is large, the two short rows detect the hit. -/
theorem Lopez.quickII {M : ℕ} (hp : (4*M+1).Prime) (hm : M % 3 = 0)
    (h : Lopez (4*M+1)) : QuickII M := by
  obtain ⟨i,r,hi,hit,_⟩ := (lopez_iff_comparable M).mp h
  obtain ⟨j,hj,hb,hf,_⟩ := dual_to_fixed hi hit
  exact (residual_shortII_iff hp hm).mp ((fixed_iff_shortII hp).mp ⟨j,r,hj,hb,hf⟩)

/-- A varying divisor pair covers the entire interval in López's Theorem 10.
The construction also works with any common multiple of 2j and 2j-1. -/
theorem lopez_of_pair {M j : ℕ} (hj : 0 < j)
    (ha : 2*j ∣ M+j) (hb : 2*j-1 ∣ M+j) : Lopez (4*M+1) := by
  have hc : (2*j).Coprime (2*j-1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ 2*j)]
    exact Nat.coprime_one_right _
  obtain ⟨w,hw⟩ := hc.mul_dvd_of_dvd_of_dvd ha hb
  have hw' := Nat.pos_of_mul_pos_left (show 0 < 2*j*(2*j-1)*w by rw [← hw]; omega)
  have h : 0 < 4*w*(2*j) := by positivity
  refine ⟨w,2*j,hw',by omega,.inr ⟨2*j-1,?_⟩⟩
  linarith only [hw,show 2*j-1+1 = 2*j by omega,
    congrArg (· * (2*j-1)) (show 4*w*(2*j)-1+1 = 4*w*(2*j) by omega)]

theorem lopez_factorial_interval {N j : ℕ} (hj : 0 < j) (hn : 2*j ≤ N) :
    Lopez (4*(N.factorial-j)+1) := by
  have hs := Nat.self_le_factorial N
  apply lopez_of_pair (j := j) hj <;> rw [Nat.sub_add_cancel (by omega)] <;>
    exact Nat.dvd_factorial (by omega) (by omega)

/-- Restricting López's product to the shared cutoff loses even this residual prime.
The dual row itself still succeeds below the cutoff, via incomparable 12 and 16. -/
theorem lopez_cutoff_2521 :
    Nat.Prime 2521 ∧ ThirdResidual 2521 ∧ QuickII 630 ∧ DualAt 630 12 16 ∧
    (∀ d n : ℕ, 0 < d → 0 < n → d*n < 22 →
      ¬ ((4*d*n-1) ∣ 2521+4*d ∨ (4*d*n-1) ∣ 2521+n)) ∧
    (4*11*2-1) ∣ (2521+2 : ℕ) := by
  have hp : Nat.Prime 2521 := by norm_num
  have hit : DualAt 630 12 16 := by unfold DualAt; decide
  refine ⟨hp,?_,⟨12,by decide,by decide,16,.inl hit⟩,hit,?_,by decide⟩
  · apply (thirdResidual_iff_no_small_offset (by decide)).mpr
    rintro t ht hb ⟨x,y,z,he,_,hy,hz,eq⟩
    have hs := (testFirst_iff hp (by decide) (by decide)
      (show 2521 < 4*x by omega) (by omega)).mpr ⟨y,z,hy,hz,eq⟩
    have h : x = 631 ∨ x = 632 ∨ x = 633 := by omega
    rcases h with rfl | rfl | rfl <;> revert hs <;> decide +kernel
  · intro d n hd hn hb
    have table : ∀ d n : Fin 22, 0 < d.val → 0 < n.val → d.val*n.val < 22 →
        ¬ ((4*d.val*n.val-1) ∣ 2521+4*d.val ∨ (4*d.val*n.val-1) ∣ 2521+n.val) := by
      decide +kernel
    exact table ⟨d,(Nat.le_mul_of_pos_right d hn).trans_lt hb⟩
      ⟨n,(Nat.le_mul_of_pos_left n hd).trans_lt hb⟩ hd hn hb

end ESC
