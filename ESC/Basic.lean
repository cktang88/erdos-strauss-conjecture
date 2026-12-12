module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ESC

def Eqn (n x y z : ℕ) : Prop :=
  4 * x * y * z = n * (x*y + x*z + y*z)

def Sol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Eqn n x y z

def Strict (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ Eqn n x y z

def Mordell (p : ℕ) : Prop :=
  p % 840 ∈ [1, 121, 169, 289, 361, 529]

end ESC
