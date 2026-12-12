module

public import ESC.Equivalence
public import ESC.Completion

@[expose] public section

namespace ESC

/-- The exact remaining Boolean assertion prior to applying any early sieve. -/
def AllSearchesSucceed : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → primeSearch p = true

theorem conjecture_iff_search : Conjecture ↔ AllSearchesSucceed := by
  rw [conjecture_iff_primes]
  constructor
  · intro h p hp hm
    exact (primeSearch_iff hp (by have := hp.two_le; omega) hm).mpr (h p hp)
  · intro h p hp
    rcases hp.eq_two_or_odd with rfl | ho
    · exact sol_two
    by_cases hm : p % 4 = 1
    · exact (primeSearch_iff hp (by have := hp.two_le; omega) hm).mp (h p hp hm)
    · exact (repeated_iff_factor hp.pos).mpr (Or.inr ⟨p, hp, dvd_refl p, by omega⟩) |>
        fun ⟨x,y,hx,hy,he⟩ => ⟨x,y,y,hx,hy,hy,he⟩

theorem disproof_iff_failed_search :
    ¬ Conjecture ↔ ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ primeSearch p = false := by
  rw [conjecture_iff_search]
  unfold AllSearchesSucceed
  push Not
  simp

end ESC
