module

public import ESC.Inverse

@[expose] public section

/-! The inverse criterion applies before testing the first three offsets.
The sign and product bounds are already available on the original factors. -/

namespace ESC.Inverse

variable {p : ℕ}

theorem of_tight (hm : Mordell p) (h : TightI p) : Hit p := by
  obtain ⟨u,a,s,_,d,e,hu,ha,_,hd,hlt,_,hs,_,he,hJ,_⟩ := h
  have hs' : s+p = 4*a*d*u := by rw [hs]; ring
  have hb : 2*a*d < p := by
    have := Nat.le_mul_of_pos_right (4*a*d) hu
    linarith
  exact of_factors hm hd hJ ha hb ⟨e,he.symm⟩ ⟨u,hs'⟩

/-- On the six Mordell classes, the two bounded tests together are exact. -/
theorem mordell_iff (hp : p.Prime) (hm : Mordell p) :
    Sol p ↔ QuickII (p/4) ∨ Hit p := by
  have h := hm
  simp [Mordell] at h
  have he : 4*(p/4)+1 = p := by omega
  have ht := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)
  rw [he] at ht
  exact ⟨fun hs => (ht.mp hs).imp_right (of_tight hm),
    Or.rec (fun hq => ht.mpr (.inl hq)) (Hit.sol hp.pos)⟩

theorem conjecture_iff_mordell :
    Conjecture ↔ ∀ p : ℕ, p.Prime → Mordell p → QuickII (p/4) ∨ Hit p := by
  rw [conjecture_iff_primes]
  refine ⟨fun h p hp hm => (mordell_iff hp hm).mp (h p hp), ?_⟩
  intro h p hp
  by_cases hm : Mordell p
  · exact (mordell_iff hp hm).mpr (h p hp hm)
  · exact sol_of_not_mordell hp hm

end ESC.Inverse
