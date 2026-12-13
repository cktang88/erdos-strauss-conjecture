module

public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

/-! Independent residue choices in groups of prime order. Each occurrence
in a list admits its own choice, even if different occurrences agree. -/

namespace ESC.Toggle

open scoped Pointwise

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

@[to_additive]
private theorem mul_growth (hp : (Fintype.card G).Prime)
    {s t : Finset G} (hs : s.Nonempty) (ht : t.Nonempty) :
    min (Fintype.card G) (s.card + t.card - 1) ≤ (s * t).card := by
  have hm : (Fintype.card G : ℕ∞) ≤ Monoid.minOrder G := by
    apply Monoid.le_minOrder_iff_forall_subgroup.mpr
    intro H hH _
    have hd := H.card_subgroup_dvd_card
    rw [Nat.card_eq_fintype_card (α:=G)] at hd
    have h := (hp.eq_one_or_self_of_dvd _ hd).resolve_left (mt Subgroup.card_eq_one.mp hH)
    rw [h]
  have h := (min_le_min_right _ hm).trans (cauchy_davenport_minOrder_mul hs ht)
  simpa only [min_le_iff,Nat.cast_le] using h

/-- The size of the product of a list of nonempty choice sets grows
by at least the sum of their excesses over one, up to saturation. -/
@[to_additive]
theorem prod_growth (hp : (Fintype.card G).Prime) (L : List (Finset G))
    (hne : ∀ s ∈ L, s.Nonempty) :
    min (Fintype.card G) ((L.map (fun s => s.card - 1)).sum + 1) ≤ L.prod.card := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.prod_nil]
    exact (min_le_right _ _).trans (by simp)
  | cons s L ih =>
    have hs := hne s (by simp)
    have hs' := Finset.card_pos.mpr hs
    have ih' := ih (fun t h => hne t (List.mem_cons_of_mem _ h))
    have ht : L.prod.Nonempty := Finset.card_pos.mp (by have := hp.pos; omega)
    rw [List.map_cons,List.sum_cons,List.prod_cons]
    have h := mul_growth hp hs ht
    omega

omit [Fintype G] in
/-- A product in a list of sets is obtained by choosing one element per set. -/
@[to_additive]
theorem extract_prod {L : List (Finset G)} {z : G} (hz : z ∈ L.prod) :
    ∃ xs : List G, List.Forall₂ (fun s x => x ∈ s) L xs ∧ xs.prod = z := by
  induction L generalizing z with
  | nil =>
    refine ⟨[], .nil, ?_⟩
    simpa [eq_comm] using hz
  | cons s L ih =>
    rw [List.prod_cons] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨xs,hxs,rfl⟩ := ih hy
    exact ⟨x::xs, .cons hx hxs, List.prod_cons⟩

/-- Every target has a selection as soon as total excess reaches order minus one. -/
@[to_additive]
theorem cover_prod (hp : (Fintype.card G).Prime) (L : List (Finset G))
    (hne : ∀ s ∈ L, s.Nonempty)
    (hlen : Fintype.card G ≤ (L.map (fun s => s.card - 1)).sum + 1) (z : G) :
    ∃ xs : List G, List.Forall₂ (fun s x => x ∈ s) L xs ∧ xs.prod = z := by
  have hg := prod_growth hp L hne
  rw [min_eq_left hlen] at hg
  have hu := Finset.eq_univ_of_card L.prod (le_antisymm (Finset.card_le_univ _) hg)
  exact extract_prod (by rw [hu]; simp)

/-- In a prime-order group, order minus one unequal pairs suffice.
The pairs may repeat and need not occur in any prescribed order. -/
@[to_additive]
theorem select_prod (hp : (Fintype.card G).Prime) (L : List (G × G))
    (hne : ∀ a ∈ L, a.1 ≠ a.2) (hlen : Fintype.card G ≤ L.length + 1) (z : G) :
    ∃ xs : List G, List.Forall₂ (fun a x => x = a.1 ∨ x = a.2) L xs ∧ xs.prod = z := by
  let f : G × G → Finset G := fun a => {a.1,a.2}
  have hf : ∀ s ∈ L.map f, s.Nonempty := by
    intro s hs
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨a.1,by simp [f]⟩
  have he : ((L.map f).map (fun s => s.card - 1)).sum = L.length := by
    clear hf hlen
    induction L with
    | nil => simp
    | cons a L ih =>
      have hc : (f a).card = 2 := Finset.card_pair (hne a (by simp))
      have hi := ih fun b hb => hne b (List.mem_cons_of_mem _ hb)
      rw [List.map_cons,List.map_cons,List.sum_cons,hc,hi,List.length_cons]
      omega
  obtain ⟨xs,hxs,hz⟩ := cover_prod hp _ hf (by rwa [he]) z
  exact ⟨xs,by simpa [List.forall₂_map_left_iff,f] using hxs,hz⟩

/-- Explicit additive version with a natural-number modulus. -/
theorem zmod {h : ℕ} (hp : h.Prime) (L : List (ZMod h × ZMod h))
    (hne : ∀ a ∈ L, a.1 ≠ a.2) (hlen : h ≤ L.length + 1) (z : ZMod h) :
    ∃ xs : List (ZMod h), List.Forall₂ (fun a x => x = a.1 ∨ x = a.2) L xs ∧
      xs.sum = z := by
  let : NeZero h := ⟨hp.ne_zero⟩
  exact select_sum (by rwa [ZMod.card]) L hne (by rwa [ZMod.card]) z

end ESC.Toggle
