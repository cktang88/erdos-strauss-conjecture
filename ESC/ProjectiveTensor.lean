module

public import ESC.SharedLabel
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! Projected pairs span a space of square classes. A single aggregate
nonresidue detects a solution with no individual signs as input. -/
namespace ESC.ProjectiveTensor

open scoped NumberTheorySymbols
open SharedLabel

variable {p a b : ℕ}

/-- No choice of orientation and no character data. -/
def Pair (p a b : ℕ) : Prop :=
  ∃ t K : ℕ, Row p t K ∧ a ∣ K ∧ b ∣ K ∧
    (a ≡ b [MOD t] ∨ t ∣ a+b)

theorem positive (hp : p.Prime) (ho : p%4=1) (hn : ¬Sol p) (h : Pair p a b) :
    J((a*b : ℕ) | p) = 1 := by
  obtain ⟨t,K,r,ha,hb,h|h⟩ := h
  · have eq : J(a | p) = J(b | p) := by
      rw [← r.transfer ho ha,← r.transfer ho hb]
      exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)
    rw [Nat.cast_mul,jacobiSym.mul_left,eq]
    rcases jacobiSym.trichotomy b p with e|e|e
    · exact (r.nonzero hp hb e).elim
    · rw [e]; norm_num
    · rw [e]; norm_num
  exact (hn (r.hit hp ha hb h)).elim

theorem product {ι : Type} (hp : p.Prime) (ho : p%4=1) (hn : ¬Sol p)
    (x y : ι → ℕ) (s : Finset ι) (h : ∀ i ∈ s, Pair p (x i) (y i)) :
    J(((∏ i ∈ s, x i * y i) : ℕ) | p) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Nat.cast_mul,jacobiSym.mul_left,
      positive hp ho hn (h i (Finset.mem_insert_self ..)),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),one_mul]

theorem force {ι : Type} (hp : p.Prime) (ho : p%4=1)
    (x y : ι → ℕ) (s : Finset ι) (h : ∀ i ∈ s, Pair p (x i) (y i))
    {N u : ℕ} (he : ∏ i ∈ s, x i * y i = N * u^2)
    (hj : J(N | p) = -1) : Sol p := by
  by_contra hn
  have he' := product hp ho hn x y s h
  rw [he,Nat.cast_mul,Nat.cast_pow,pow_two,jacobiSym.mul_left,
    jacobiSym.mul_left,hj] at he'
  nlinarith [sq_nonneg J(u | p)]

/-- All three projected entries are fixed before inspecting their orientations.
The sign is read off the entire fixed factor of the short row. -/
theorem progression {m : ℕ} (hp : p.Prime) (ho : p%4=1)
    (h : p + 359 = 4 * (729300*m)) (hl : 359 < p) : Sol p := by
  have r : Row p 359 (729300*m) := ⟨by decide,.inr ⟨h,hl⟩⟩
  have hd : 729300 ∣ 729300*m := Nat.dvd_mul_right ..
  let x : Fin 3 → ℕ := ![1100,11050,1950]
  let y : Fin 3 → ℕ := ![13260,1716,48620]
  apply force (N:=729300) (u:=189618000) hp ho x y Finset.univ
  · intro i _
    refine ⟨359,_,r, Dvd.dvd.trans ?_ hd,Dvd.dvd.trans ?_ hd,?_⟩
    all_goals fin_cases i <;> decide
  · decide
  rw [← r.transfer ho hd]
  norm_num

/-- Least nonresidue 37 can be synthesized across two direct rows and
one reciprocal row even when it cannot serve as the squarefree coefficient. -/
theorem mixed : Sol 7257721 := by
  let x : Fin 5 → ℕ := ![11,89,79,3293,65]
  let y : Fin 5 → ℕ := ![41238,977210,88,29,15034]
  apply force (N:=37) (u:=26301282716280) (by norm_num) (by decide) x y Finset.univ
  · intro i _
    let t : Fin 5 → ℕ := ![167,719,167,51,719]
    let K : Fin 5 → ℕ := ![1814472,1304575350,1814472,1814443,1304575350]
    refine ⟨t i,K i,?_,?_,?_,?_⟩
    · unfold Row
      fin_cases i <;> decide
    all_goals fin_cases i <;> decide
  · decide
  norm_num

end ESC.ProjectiveTensor
