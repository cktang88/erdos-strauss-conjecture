module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite second-moment steps for conditional avoidance by largest prime.
The analytic estimates, local laws and compactness argument are on paper. -/
namespace ESC.GlobalMark

open Finset

/-- Collapse the joint bound for two labels to single-modulus moments.
In the application the symmetric kernel contains the reciprocal lcm. -/
theorem pair_bound {I : Type*} [Fintype I] (a : I → ℚ) (K : I → I → ℚ)
    (hs : ∀ i j, K i j = K j i) (hk : ∀ i j, 0 ≤ K i j) :
    ∑ i, ∑ j, a i * a j * K i j ≤ ∑ i, a i ^ 2 * ∑ j, K i j := by
  have h : ∑ i, ∑ j, (a i * a j * K i j + a i * a j * K i j) ≤
      ∑ i, ∑ j, (a i ^ 2 * K i j + a j ^ 2 * K j i) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← hs i j]
    nlinarith [mul_nonneg (sq_nonneg (a i - a j)) (hk i j)]
  simp_rw [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => a j ^ 2 * K j i)] at h
  simp_rw [mul_sum]
  linarith only [h]

/-- At one prime, group the load contributions by reduced modulus.
Cross moments of pairs of contributions may be estimated without any
independence. Only row sums of the common symmetric kernel are needed. -/
theorem stage {Ω I : Type*} [Fintype Ω] [Fintype I]
    (mass : Ω → ℚ) (f : I → Ω → ℚ) (a : I → ℚ) (K : I → I → ℚ)
    (hs : ∀ i j, K i j = K j i) (hk : ∀ i j, 0 ≤ K i j)
    (cross : ∀ i j, ∑ x, mass x * (f i x * f j x) ≤ a i * a j * K i j) :
    ∑ x, mass x * (∑ i, f i x)^2 ≤ ∑ i, a i^2 * ∑ j, K i j := by
  apply le_trans _ (pair_bound a K hs hk)
  have expand (x : Ω) : mass x * (∑ i, f i x)^2 =
      ∑ i, ∑ j, mass x * (f i x * f j x) := by
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => cross i j

/-- A stage at which the total conditional load exceeds 1/2 is charged
four times its squared load. Stages need not be independent. -/
theorem survives {Ω Q : Type*} [Fintype Ω] [Fintype Q]
    (mass : Ω → ℚ) (load : Q → Ω → ℚ) (hm : ∀ x, 0 ≤ mass x)
    (ht : 4 * (∑ q, ∑ x, mass x * (load q x)^2) < ∑ x, mass x) :
    ∃ x, 0 < mass x ∧ ∀ q, load q x ≤ 1/2 := by
  by_contra! h
  apply ht.not_ge
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hn : ∀ q ∈ (univ : Finset Q), 0 ≤ mass x * (load q x)^2 :=
    fun q _ => mul_nonneg (hm x) (sq_nonneg _)
  rcases (hm x).eq_or_lt with hx | hx
  · rw [← hx]
    simp
  obtain ⟨q,hq⟩ := h x hx
  have hl := single_le_sum hn (mem_univ q)
  have hsq : 0 ≤ 4 * (load q x)^2 - 1 := by nlinarith
  nlinarith [mul_nonneg hx.le hsq]

end ESC.GlobalMark
