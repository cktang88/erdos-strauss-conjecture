module

public import ESC.Saturation

@[expose] public section

/-! Prescribed return counts in the divisor support. -/
namespace ESC.TwoReturns
open Finset

variable {t n K : ℕ} {D B : Finset (ZMod t)}

def sources (B D : Finset (ZMod t)) (r : ZMod t) : Finset (ZMod t) :=
  B.filter fun a => r*a ∈ D

/-- A common source gives opposite divisors. -/
theorem force (hn : 0 < n) (hr : n+t=4*K)
    (hd : ∀ a ∈ D, ∃ d : ℕ, d ∣ K ∧ (d : ZMod t) = a)
    (r : ZMod t)
    (size : B.card < (sources B D r).card + (sources B D (-n*r)).card) :
    AtOffset n t := by
  by_contra miss
  have sep : Disjoint (sources B D r) (sources B D (-n*r)) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨x,hx,ex⟩ := hd _ (mem_filter.mp ha).2
    obtain ⟨y,hy,ey⟩ := hd _ (mem_filter.mp ha').2
    apply miss
    apply atOffset_of_pair hn hr (Nat.mul_dvd_mul_left n hx) (dvd_mul_of_dvd_right hy n)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ex, ey]
    ring
  have h := card_le_card (union_subset (filter_subset (fun a => r*a ∈ D) B)
    (filter_subset (fun a => -(n : ZMod t)*r*a ∈ D) B))
  change ((sources B D r) ∪ (sources B D (-n*r))).card ≤ B.card at h
  rw [card_union_of_disjoint sep] at h
  omega

private theorem liftSupport (a : ZMod t) (ha : a ∈ divisorSupport t K) :
    ∃ d : ℕ, d ∣ K ∧ (d : ZMod t) = a := by
  obtain ⟨d,hd,he⟩ := mem_image.mp ha
  exact ⟨d,(Nat.mem_divisors.mp hd).1,he⟩

theorem bound (hn : 0 < n) (hr : n+t=4*K) (miss : ¬ AtOffset n t)
    (r : ZMod t) (B : Finset (ZMod t)) :
    (sources B (divisorSupport t K) r).card +
      (sources B (divisorSupport t K) (-n*r)).card ≤ B.card :=
  le_of_not_gt fun h => miss (force hn hr liftSupport r h)

/-- Even with no count for the multiplier n itself, the missed row has
to leave a separate position for each return under -n^2. -/
theorem second (hn : 0 < n) (ht : 0 < t) (hr : n+t=4*K)
    (hc : t.Coprime (n*K)) (miss : ¬ AtOffset n t) :
    let A := divisorSupport t K
    2 * (A.card + (sources A A (-(n : ZMod t)*n)).card) ≤ t.totient := by
  let A := divisorSupport t K
  let U := divisorSupport t (n*K)
  let r := (n : ZMod t)
  let F := sources A A (-r*r)
  have hi : IsUnit r :=
    (ZMod.isUnit_iff_coprime n t).mpr (hc.of_dvd_right (Nat.dvd_mul_right n K)).symm
  have hb := Nat.mul_pos hn (show 0 < K by omega)
  have hs : A ∪ F.image (r * ·) ⊆ U := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨d,hd,rfl⟩ := liftSupport a h
      exact mem_image.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd n,hb.ne'⟩,rfl⟩
    obtain ⟨b,hb',rfl⟩ := mem_image.mp h
    obtain ⟨d,hd,rfl⟩ := liftSupport b (mem_filter.mp hb').1
    exact mem_image.mpr ⟨n*d,Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left n hd,hb.ne'⟩,Nat.cast_mul ..⟩
  have hdis : Disjoint A (F.image (r * ·)) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ha'
    have hh := bound hn hr miss r {b}
    have h₁ : b ∈ sources {b} A r := mem_filter.mpr ⟨mem_singleton_self _,ha⟩
    have h₂ : b ∈ sources {b} A (-r*r) :=
      mem_filter.mpr ⟨mem_singleton_self _,(mem_filter.mp hb').2⟩
    rw [card_singleton] at hh
    exact absurd hh (not_le.mpr (Nat.add_le_add
      (card_pos.mpr ⟨b,h₁⟩) (card_pos.mpr ⟨b,h₂⟩)))
  have step := card_le_card hs
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hi.mul_right_injective] at step
  exact (Nat.mul_le_mul_left 2 step).trans (support_bound_of_no_offset hn ht hr hc miss)

/-- The two returns count seven and ten of the sixteen residues.
The ordinary support and the totient bound both allow this row to fail. -/
theorem example69001 : AtOffset 69001 87 := by
  let L : Finset ℕ := {1,2,4,8,17,34,68,136,127,254,508,1016,2159,4318,8636,17272}
  let A := L.image (fun x : ℕ => (x : ZMod 87))
  apply force (D:=A) (B:=A) (K:=17272) (by decide) (by decide) _ (69001 : ZMod 87)
  · decide +kernel
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    have h : ∀ d ∈ L, d ∣ 17272 := by decide +kernel
    exact ⟨d,h d hd,rfl⟩

end ESC.TwoReturns
