module

public import ESC.Encounter
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section

/-! Signed measurements of the ordered prime pairs in Encounter.
PrimeLogs is an explicit, weaker input suggested by openai/math,
lean/ComparatorChallenges/ComplexLogarithms.lean, family 382.
No external theorem is imported or added to the axiom set. -/

noncomputable section

namespace ESC.LogScore
open MvPolynomial

abbrev Edge := Nat.Primes × Nat.Primes

def L (r : Nat.Primes) : ℝ := Real.log (r.val : ℝ)

def PrimeLogs : Prop := AlgebraicIndependent ℚ L

/-- A square on the first variable distinguishes the two orientations.
A repeated prime gives a cube. -/
def powers (e : Edge) : Nat.Primes →₀ ℕ :=
  Finsupp.single e.1 2 + Finsupp.single e.2 1

theorem distinct : Function.Injective powers := by
  rintro ⟨q,r⟩ ⟨u,v⟩ h
  have hq : q = u := by
    have hh := DFunLike.congr_fun h q
    simp only [powers,Finsupp.add_apply,Finsupp.single_apply] at hh
    split_ifs at hh <;> first | symm; assumption | norm_num at hh
  subst u
  have hr : r = v := by
    have hh := DFunLike.congr_fun h r
    simp only [powers,Finsupp.add_apply,Finsupp.single_apply] at hh
    split_ifs at hh <;> first | symm; assumption | norm_num at hh
  subst v
  rfl

def measure (E : Finset Edge) (w : Edge → ℚ) : ℝ :=
  ∑ e ∈ E, (w e : ℝ) * L e.1 ^ 2 * L e.2

theorem recover (h : PrimeLogs) (E : Finset Edge) (w : Edge → ℚ) :
    measure E w = 0 ↔ ∀ e ∈ E, w e = 0 := by
  let P : MvPolynomial Nat.Primes ℚ := ∑ e ∈ E, monomial (powers e) (w e)
  have he : aeval L P = measure E w := by
    unfold P measure
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold powers
    rw [monomial_add_single,← zero_add (Finsupp.single e.1 2),monomial_add_single,
      monomial_zero']
    simp
  constructor
  · intro hz e hx
    have hP : P = 0 := (algebraicIndependent_iff_injective_aeval.mp h)
      (show aeval L P = aeval L 0 by rw [he,hz,map_zero])
    have hh := congrArg (fun A : MvPolynomial Nat.Primes ℚ => A.coeff (powers e)) hP
    unfold P at hh
    rw [coeff_sum,Finset.sum_eq_single_of_mem e hx] at hh
    · simpa [coeff_monomial] using hh
    · intro f _ hne
      rw [coeff_monomial,ite_eq_right (fun hh => hne (distinct hh))]
  · intro hw
    exact Finset.sum_eq_zero fun e he => by simp [hw e he]

def edges (p t : ℕ) : Finset Edge := by
  classical
  let S : Finset Nat.Primes := (p*t+1).primeFactors.subtype Nat.Prime
  exact (S ×ˢ S).filter fun e => ∃ m, Encounter.Test p t e.1.val e.2.val m

theorem nonempty (p t : ℕ) : (edges p t).Nonempty ↔ Encounter.Found p t := by
  classical
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e.1.val,e.2.val,(Finset.mem_filter.mp he).2⟩
  rintro ⟨q,r,m,h⟩
  refine ⟨(⟨q,h.seed⟩,⟨r,h.next⟩),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,m,h⟩⟩
  · exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr
      ⟨h.seed,⟨4*r*m,by rw [h.row];dsimp;ring⟩,by omega⟩)
  · exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr
      ⟨h.next,⟨4*q*m,by rw [h.row];dsimp;ring⟩,by omega⟩)

/-- The sufficient direction needs no transcendence hypothesis. -/
theorem found {p t : ℕ} {w : Edge → ℚ} (hs : measure (edges p t) w ≠ 0) :
    Encounter.Found p t := by
  apply (nonempty p t).mp
  by_contra h
  exact hs (by simp [measure, Finset.not_nonempty_iff_eq_empty.mp h])

theorem exact (h : PrimeLogs) (p t : ℕ) (w : Edge → ℚ) (hw : ∀ e, w e ≠ 0) :
    measure (edges p t) w ≠ 0 ↔ Encounter.Found p t := by
  refine ⟨found,fun hf hz => ?_⟩
  obtain ⟨e,he⟩ := (nonempty p t).mpr hf
  exact hw e ((recover h _ _).mp hz e he)

end ESC.LogScore

end
