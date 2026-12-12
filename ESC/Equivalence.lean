module

public import ESC.Statement
public import ESC.Distinct

@[expose] public section

namespace ESC

/-- Strictly ordered positive denominators for n > 2 and the usual formulation
for n ≥ 2 give equivalent global existence problems. -/
theorem conjecture_iff_problem242 : Conjecture ↔ Problem242 := by
  rw [conjecture_iff_nat, problem242_iff_nat]
  constructor
  · exact fun h n hn => (sol_iff_strict hn).mp (h n hn.le)
  · intro h n hn
    rcases eq_or_lt_of_le hn with e | e
    · rw [← e]
      exact sol_two
    · exact (sol_iff_strict e).mpr (h n e)

end ESC
