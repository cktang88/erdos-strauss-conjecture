module

public import ESC.Saturation

@[expose] public section

/-! Count the new divisor residues created by multiplying x by n. -/

namespace ESC

/-- Each step moves at most |U ∖ A| elements out of A if U contains rA. -/
private theorem movement {t : ℕ} (r : ZMod t) (A U : Finset (ZMod t))
    (h : ∀ a ∈ A, r*a ∈ U) (k : ℕ) :
    (A.image (r^k * ·) \ A).card ≤ k*(U \ A).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let B := A.image (r^k * ·) \ A
    have hs : A.image (r^(k+1) * ·) \ A ⊆ (U \ A) ∪ B.image (r * ·) := by
      intro a ha
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h₁
      rw [pow_succ', mul_assoc] at h₂ ⊢
      by_cases hh : r^k*b ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h _ hh,h₂⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨b,hb,rfl⟩,hh⟩,rfl⟩)
    rw [Nat.succ_mul, Nat.add_comm (k*(U \ A).card)]
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans ih) _))

/-- At a failed reduced offset, an exponent n^(k+1) = -1 forces
(k+1)|D(x)| ≤ k|D(nx)|, where D denotes the divisor support modulo t. -/
theorem rotation_growth {n t x k : ℕ} (hn : 0 < n) (hx : n+t = 4*x)
    (hc : t.Coprime (n*x)) (hf : ¬ AtOffset n t)
    (hk : (n : ZMod t)^(k+1) = -1) :
    (k+1)*(divisorSupport t x).card ≤ k*(divisorSupport t (n*x)).card := by
  let A := divisorSupport t x
  let U := divisorSupport t (n*x)
  let r : ZMod t := n
  have hx' : 0 < x := by omega
  have hb := Nat.mul_pos hn hx'
  have hu : IsUnit r :=
    (ZMod.isUnit_iff_coprime n t).mpr (hc.of_dvd_right (Nat.dvd_mul_right n x)).symm
  have hsub : A ⊆ U := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨d,Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp hd).1 n,hb.ne'⟩,rfl⟩
  have hmul : ∀ a ∈ A, r*a ∈ U := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨n*d,Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left n (Nat.mem_divisors.mp hd).1,hb.ne'⟩,Nat.cast_mul ..⟩
  have hd : Disjoint (A.image (r^k * ·)) A := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp ha
    have ho := hmul _ ha'
    rw [← mul_assoc,← pow_succ',show r^(k+1) = -1 from hk,neg_one_mul] at ho
    exact hf ((atOffset_iff_opposite hn hx hc).mpr ⟨_,hsub hb',ho⟩)
  have h := movement r A U hmul k
  rw [Finset.sdiff_eq_self_of_disjoint hd,Finset.card_image_of_injective _
    (hu.pow k).mul_right_injective] at h
  change (k+1)*A.card ≤ k*U.card
  rw [← Finset.card_sdiff_add_card_eq_card hsub,mul_add,add_mul,one_mul,add_comm (k*A.card)]
  exact Nat.add_le_add_right h _

theorem rotation_bound {n t x k : ℕ} (hn : 0 < n) (ht : 0 < t) (hx : n+t = 4*x)
    (hc : t.Coprime (n*x)) (hf : ¬ AtOffset n t) (hk : (n : ZMod t)^(k+1) = -1) :
    2*(k+1)*(divisorSupport t x).card ≤ k*t.totient := by
  have h := rotation_growth hn hx hc hf hk
  have h' := support_bound_of_no_offset hn ht hx hc hf
  linarith only [h,Nat.mul_le_mul_left k h']

end ESC
