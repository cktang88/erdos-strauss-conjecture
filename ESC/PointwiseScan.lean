module

public import ESC.Inverse

@[expose] public section

/-! Local restrictions on transferring avoidance of a finite set of residues. -/

namespace ESC.PointwiseScan

variable {K : Type*} [Field K] {S : Finset K} {m p n : K}

/-- A uniform transfer of avoidance must preserve the product of the forbidden residues. -/
theorem scalar_order (h0 : 0 ∉ S) (hm : m ≠ 0)
    (ht : ∀ x : K, x ≠ 0 → x ∉ S → m*x ∉ S) : m^S.card = 1 := by
  classical
  have h : S ⊆ S.image (m * ·) := by
    intro x hx
    have hx' : x ≠ 0 := by rintro rfl; exact h0 hx
    have he : m*(m⁻¹*x) = x := mul_inv_cancel_left₀ hm x
    refine Finset.mem_image.mpr ⟨m⁻¹*x,?_,he⟩
    by_contra hn
    exact ht _ (mul_ne_zero (inv_ne_zero hm) hx') hn (by rwa [he])
  have hi : Set.InjOn (m * ·) (↑S : Set K) := fun _ _ _ _ h => mul_left_cancel₀ hm h
  have hn : (∏ x ∈ S, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro x hx he
    exact h0 (he ▸ hx))
  apply mul_right_cancel₀ hn
  rw [one_mul,← Finset.prod_const,← Finset.prod_mul_distrib]
  have hp := Finset.prod_image (f := fun x : K => x) hi
  rw [← Finset.eq_of_subset_of_card_le h Finset.card_image_le] at hp
  exact hp.symm

/-- Either orientation yields a short power identity for the input and output. -/
theorem transfer_power (h0 : 0 ∉ S) (hi : ∀ x ∈ S, x⁻¹ ∈ S) (hm : m ≠ 0) (hp : p ≠ 0)
    (ht : (m*p = n ∧ ∀ x : K, x ≠ 0 → x ∉ S → m*x ∉ S) ∨
      (m*p⁻¹ = n ∧ ∀ x : K, x ≠ 0 → x ∉ S → m*x⁻¹ ∉ S)) :
    n^S.card = p^S.card ∨ (n*p)^S.card = 1 := by
  rcases ht with ⟨rfl,h⟩|⟨rfl,h⟩
  · left
    rw [mul_pow,scalar_order h0 hm h,one_mul]
  · right
    rw [mul_assoc,inv_mul_cancel₀ hp,mul_one]
    apply scalar_order h0 hm
    intro x hx hn
    have h' : x⁻¹ ∉ S := fun hc => hn (by simpa using hi _ hc)
    simpa using h _ (inv_ne_zero hx) h'

end ESC.PointwiseScan
