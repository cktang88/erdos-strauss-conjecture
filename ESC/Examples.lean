module

public import ESC.Claims

@[expose] public section

namespace ESC

/-- The fallback triple is wrong here. A working triple is in row 3,
column 1712, outside the Python loop. The separate exhaustive check of the
million tested cells is in scripts/check_examples.py. -/
theorem rectangle_example :
    12853^2 = (165199609 : ℕ) ∧ ¬ Claims.fallback 165199609 ∧
    Eqn 165199609 41299906 454848554864164 120723104252648556322105076 ∧
    Strict 165199609 := by
  have h : Eqn 165199609 41299906 454848554864164 120723104252648556322105076 := by
    unfold Eqn
    decide
  exact ⟨by decide, Claims.fallback_fails 82599804, h,
    41299906,454848554864164,120723104252648556322105076,by decide,by decide,by decide,h⟩

end ESC
