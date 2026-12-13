module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Two finite steps of the weighted independence obstruction.
The prime labelling and asymptotic estimates are separate paper arguments. -/
namespace ESC.PointwiseMoment
open Polynomial

/-- A nonconstant product with nonzero derivative cannot have square
class modulo X^(k+1) if the total degree is at most k. -/
theorem noSquare {k : ℕ} {P : (ZMod 2)[X]} (hpos : P.natDegree ≠ 0)
    (hd : P.natDegree ≤ k) (hn : derivative P ≠ 0) (Q : (ZMod 2)[X]) :
    ¬ X^(k+1) ∣ P-Q^2 := by
  rintro ⟨R,hR⟩
  have h := congrArg derivative hR
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [derivative_sub, derivative_sq, h2, map_zero, zero_mul, zero_mul, sub_zero,
    derivative_mul, derivative_pow, Nat.add_sub_cancel] at h
  have hdv : X^k ∣ derivative P := by
    rw [h]
    apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hle := natDegree_le_of_dvd hdv hn
  rw [natDegree_X_pow] at hle
  have := natDegree_derivative_lt hpos
  omega

/-- A genuine moment identity on each term suffices even with signed
coefficients. The sums are unnormalized, with the second sample repeated
once per seed. One seed lands entirely in the exceptional set. -/
theorem lower {Ω T I : Type*} [Fintype Ω] [Fintype T] [Fintype I]
    (F : Ω → ℚ) (c : I → ℚ) (f : I → Ω → ℚ) (sample : T → Ω → Ω)
    (seed : T) (nonneg : ∀ x, 0 ≤ F x) (major : ∀ x, 1 ≤ F (sample seed x))
    (rep : ∀ x, F x = ∑ i, c i * f i x)
    (matchMoments : ∀ i, ∑ t, ∑ x, f i (sample t x) =
      (Fintype.card T : ℚ) * ∑ x, f i x) :
    (Fintype.card Ω : ℚ) ≤ (Fintype.card T : ℚ) * ∑ x, F x := by
  calc
    _ = ∑ _x : Ω, (1 : ℚ) := by simp
    _ ≤ ∑ x, F (sample seed x) := Finset.sum_le_sum fun x _ => major x
    _ ≤ ∑ t, ∑ x, F (sample t x) :=
      Finset.single_le_sum (f := fun t => ∑ x, F (sample t x))
        (fun _ _ => Finset.sum_nonneg fun _ _ => nonneg _) (Finset.mem_univ seed)
    _ = _ := by
      simp_rw [rep]
      simp_rw [show ∀ y : Ω → Ω, (∑ x, ∑ i, c i * f i (y x)) =
        ∑ i, c i * ∑ x, f i (y x) from fun y => by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, matchMoments]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

end ESC.PointwiseMoment
