module

public import ESC.Toggle
public import ESC.NormDivisor

@[expose] public section

/-! Turn growth in a prime-order subgroup into a genuine divisor
of p²+4du². Each block spends only its allocated factor. -/

namespace ESC.NormGrowth

variable {G : Type*} [Group G] {m p d u : ℕ}

/-- After extracting a common residue, the allowed divisors of this factor
realize a prescribed set of group elements. -/
structure Block (φ : G →* ZMod m) where
  factor : ℕ
  base : ZMod m
  choices : Finset G
  inhabited : choices.Nonempty
  realize : ∀ x ∈ choices, ∃ b : ℕ, b ∣ factor ∧ (b : ZMod m) = base * φ x

variable {φ : G →* ZMod m}

theorem assemble (L : List (Block φ)) (xs : List G)
    (hx : List.Forall₂ (fun s x => x ∈ s) (L.map Block.choices) xs) :
    ∃ b : ℕ, b ∣ (L.map Block.factor).prod ∧
      (b : ZMod m) = (L.map Block.base).prod * φ xs.prod := by
  induction L generalizing xs with
  | nil =>
    cases hx
    exact ⟨1,dvd_refl _,by simp⟩
  | cons b L ih =>
    rw [List.map_cons] at hx
    cases hx with
    | cons h ht =>
      obtain ⟨a,ha,ea⟩ := b.realize _ h
      obtain ⟨c,hc,ec⟩ := ih _ ht
      refine ⟨a*c,by rw [List.map_cons,List.prod_cons];exact Nat.mul_dvd_mul ha hc,?_⟩
      rw [Nat.cast_mul,ea,ec,List.map_cons,List.prod_cons,List.prod_cons,map_mul]
      ring

variable [Fintype G] [DecidableEq G]

/-- Allow an unused cofactor and a separate forced factor r, for instance
to fix the parity class modulo four. -/
theorem cover (hp : (Fintype.card G).Prime) (L : List (Block φ))
    (hlen : Fintype.card G ≤ (L.map (fun b => b.choices.card-1)).sum + 1)
    {r N : ℕ} (hb : r * (L.map Block.factor).prod ∣ N) (z : G) :
    ∃ b : ℕ, b ∣ N ∧ (b : ZMod m) = r * (L.map Block.base).prod * φ z := by
  have hn : ∀ s ∈ L.map Block.choices, s.Nonempty := by
    intro s hs
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
    exact b.inhabited
  obtain ⟨xs,hxs,hz⟩ := Toggle.cover_prod hp _ hn (by rw [List.map_map]; exact hlen) z
  obtain ⟨b,hd,he⟩ := assemble L xs hxs
  exact ⟨r*b,(Nat.mul_dvd_mul_left _ hd).trans hb,by rw [Nat.cast_mul,he,hz];ring⟩

theorem opposite (hc : p.Coprime (4*d*u)) (hd : 0 < d) (hu : 0 < u)
    {ψ : G →* ZMod (4*d*u)} (hp : (Fintype.card G).Prime) (L : List (Block ψ))
    (hlen : Fintype.card G ≤ (L.map (fun b => b.choices.card-1)).sum + 1)
    {r : ℕ} (hb : r * (L.map Block.factor).prod ∣ p^2+4*d*u^2)
    (z : G) (hz : (r : ZMod (4*d*u)) * (L.map Block.base).prod * ψ z = -p) :
    ∃ t, Unitary.Opposite p t := by
  obtain ⟨b,hdv,he⟩ := cover hp L hlen hb z
  apply NormDivisor.opposite hc hd hu hdv
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,he,hz,neg_add_cancel]

end ESC.NormGrowth
