module

public import ESC.Mordell
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
Finite part of the C1 orbit argument in programs/C.md. A vertex carries
a sign on each of two independently chosen ratios. The direct test
wants different signs and the translated test wants the same sign.
The theorem atOffset decodes either event into an actual completion.
The supply of projected ratios and the sieve are separate paper arguments.
-/

namespace ESC.OddCycle

variable {ι : Type} [Fintype ι]

def sign (a : Bool) : ℤ := if a then -1 else 1

def direct (a b : Bool) : ℕ := if a = b then 0 else 1
def reflected (a b : Bool) : ℕ := if a = b then 1 else 0

def hits (σ : Equiv.Perm ι) (α β : ι → Bool) : ℕ :=
  ∑ i, (direct (α i) (β i) + reflected (α (σ i)) (β i))

private theorem oneStep (a b c : Bool) :
    (-1 : ℤ) ^ (direct a b + reflected c b) = -1 * (sign a * sign c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem parity (σ : Equiv.Perm ι) (α β : ι → Bool)
    (ho : Odd (Fintype.card ι)) :
    (-1 : ℤ) ^ hits σ α β = -1 := by
  have hs (a : Bool) : sign a * sign a = 1 := by cases a <;> decide
  unfold hits
  rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [oneStep]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ho.neg_one_pow,
    Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => sign (α i)),
    ← Finset.prod_mul_distrib]
  simp [hs]

theorem witness (σ : Equiv.Perm ι) (α β : ι → Bool)
    (ho : Odd (Fintype.card ι)) :
    ∃ i, α i ≠ β i ∨ α (σ i) = β i := by
  by_contra h
  have neither (i : ι) : α i = β i ∧ α (σ i) ≠ β i := by
    exact ⟨by by_contra hn; exact h ⟨i, Or.inl hn⟩, fun e => h ⟨i, Or.inr e⟩⟩
  have hz : hits σ α β = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [direct, reflected, (neither i).1, (neither i).2]
  have bad := parity σ α β ho
  rw [hz, pow_zero] at bad
  contradiction

/-- Cover the same projected orbit by ratios of divisors of A and B.
The action of the permutation on labels is multiplication by -p. -/
theorem atOffset {p q x A B : ℕ} (hp : 0 < p) (hx : p + q = 4*x)
    (hab : A*B ∣ x) (σ : Equiv.Perm ι) (ho : Odd (Fintype.card ι))
    (label : ι → ZMod q) (step : ∀ i, label (σ i) = -(p : ZMod q) * label i)
    (α β : ι → Bool) (a b c d : ι → ℕ)
    (ha : ∀ i, a i ∣ A) (hb : ∀ i, b i ∣ A)
    (hc : ∀ i, c i ∣ B) (hd : ∀ i, d i ∣ B)
    (hleft : ∀ i, (a i : ZMod q) = (sign (α i) : ZMod q) * label i * b i)
    (hright : ∀ i, (c i : ZMod q) = (sign (β i) : ZMod q) * label i * d i) :
    AtOffset p q := by
  have left (i j : ι) : a i * d j ∣ p*x :=
    ((Nat.mul_dvd_mul (ha i) (hd j)).trans hab).trans (Nat.dvd_mul_left x p)
  obtain ⟨i, hi | hi⟩ := witness σ α β ho
  · have opp (u v : Bool) (h : u ≠ v) : sign u = -sign v := by
      cases u <;> cases v <;> first | contradiction | decide
    have right : b i * c i ∣ p*x :=
      ((Nat.mul_dvd_mul (hb i) (hc i)).trans hab).trans (Nat.dvd_mul_left x p)
    apply atOffset_of_pair hp hx (left i i) right
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      hleft, hright, opp _ _ hi, Int.cast_neg]
    ring
  · have right : p * (b (σ i) * c i) ∣ p*x :=
      Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul (hb (σ i)) (hc i)).trans hab)
    apply atOffset_of_pair hp hx (left (σ i) i) right
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, hleft, hright, hi, step]
    ring

end ESC.OddCycle
