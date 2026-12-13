module

public import ESC.Negative
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! A fixed target for divisor products after reserving one factor on
the reciprocal row. The shift may be composite. -/

namespace ESC.Mixing

variable {p t q m : ℕ}

/-- A score involving ordinary squares, not squared absolute values. -/
noncomputable def score (t m : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ t, χ (-4) * (∑ d ∈ m.divisors, χ d)^2

theorem character_sum [NeZero t] (m : ℕ) : score t m =
    ∑ d ∈ m.divisors, ∑ e ∈ m.divisors,
      if t ∣ 4*(d*e)+1 then (t.totient:ℂ) else 0 := by
  unfold score
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [← map_mul]
  rw [DirichletCharacter.sum_characters_eq]
  have he : (-4:ZMod t)*(↑d*↑e) = 1 ↔ t ∣ 4*(d*e)+1 := by
    rw [neg_mul, neg_eq_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff]
    push_cast
    simp [add_comm]
  simp_rw [he]

theorem score_iff [NeZero t] (hm : 0 < m) :
    score t m ≠ 0 ↔ ∃ D : ℕ, D ∣ m^2 ∧ t ∣ 4*D+1 := by
  rw [character_sum]
  constructor
  · intro h
    by_contra! miss
    apply h
    exact Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e he =>
      ite_eq_right (miss _ (by rw [sq]; exact Nat.mul_dvd_mul (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp he).1))
  rintro ⟨D,hD,ht⟩
  rw [sq] at hD
  obtain ⟨d,e,hd,he,rfl⟩ := Nat.dvd_mul.mp hD
  have hpos : 0 < ∑ u ∈ m.divisors, ∑ v ∈ m.divisors,
      if t ∣ 4*(u*v)+1 then t.totient else 0 := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨d, Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨e, Nat.mem_divisors.mpr ⟨he,hm.ne'⟩,?_⟩
    rw [ite_eq_left ht]
    exact Nat.totient_pos.mpr (NeZero.pos _)
  exact_mod_cast hpos.ne'

/-- Removing a single factor q leaves a target independent of q. -/
theorem target (eq : p*t+1 = 4*q*m) :
    (∃ D : ℕ, D ∣ m^2 ∧ t ∣ 4*D+1) ↔
    ∃ u v : ℕ, u*v ∣ m ∧ t ∣ u+q*v := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  have hco : t.Coprime (4*q*m) := by
    rw [← eq, add_comm, mul_comm p, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  constructor
  · rintro ⟨D,hD,ht⟩
    rw [sq] at hD
    obtain ⟨d,e,hd,he,rfl⟩ := Nat.dvd_mul.mp hD
    obtain ⟨v,hv⟩ := he
    have hc := hco.of_dvd_right (show 4*e ∣ 4*q*m by
      rw [hv]; exact ⟨q*v,by ring⟩)
    have hsum : t ∣ d+q*v := by
      apply hc.dvd_of_dvd_mul_left
      rw [show 4*e*(d+q*v) = 4*(d*e)+1+p*t by
        rw [hv] at eq; linarith only [eq]]
      exact dvd_add ht (Nat.dvd_mul_left _ _)
    have hv' : v ∣ m := ⟨e,hv.trans (mul_comm ..)⟩
    obtain ⟨g,a,b,hg,hab,ha,hb⟩ := Nat.exists_coprime'
      (Nat.gcd_pos_of_pos_left v (Nat.pos_of_dvd_of_pos hd hm))
    have hd' : a ∣ d := ⟨g,ha⟩
    have hv'' : b ∣ v := ⟨g,hb⟩
    have hcg := hco.of_dvd_right ((show g ∣ d from ⟨a,ha.trans (mul_comm ..)⟩).trans
      (hd.trans (Nat.dvd_mul_left _ _)))
    refine ⟨a,b,hab.mul_dvd_of_dvd_of_dvd (hd'.trans hd) (hv''.trans hv'),?_⟩
    apply hcg.dvd_of_dvd_mul_right
    rwa [add_mul,mul_assoc q,← hb,←ha]
  rintro ⟨u,v,⟨w,hw⟩,hs⟩
  refine ⟨u*(u*w),?_,?_⟩
  · rw [sq,hw]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
      ⟨v,by ring⟩
  apply (Nat.dvd_add_left (Nat.dvd_mul_left t p)).mp
  rw [show 4*(u*(u*w))+1+p*t = 4*(u*w)*(u+q*v) by
    rw [hw] at eq; linarith only [eq]]
  exact dvd_mul_of_dvd_right hs _

theorem solve [NeZero t] (hp : p.Prime) (eq : p*t+1 = 4*q*m)
    (hs : score t m ≠ 0) : Sol p := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  obtain ⟨u,v,⟨d,hd⟩,ht⟩ := (target eq).mp ((score_iff hm).mp hs)
  apply Windows.sol (S:=0) (E:=t+1) (B:=0) (C:=0) hp
  refine .inr (.inl ⟨t,u,q*v,d,NeZero.pos _,by omega,?_,ht⟩)
  rw [eq,hd]; ring

theorem of_divisor (hp : p.Prime) (ht : 0 < t) (eq : p*t+1 = 4*q*m)
    {D : ℕ} (hd : D ∣ m^2) (hs : t ∣ 4*D+1) : Sol p := by
  let : NeZero t := ⟨ht.ne'⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  exact solve hp eq ((score_iff hm).mpr ⟨D,hd,hs⟩)

noncomputable def phase {t : ℕ} (m : ℕ) (χ : DirichletCharacter ℂ t) : ℝ :=
  (χ (-4) * (∑ d ∈ m.divisors, χ d)^2).re

/-- The negative part must pay for at least the entire principal term
if no product hits. This includes an arbitrary composite modulus. -/
theorem defect [NeZero t] (hc : t.Coprime (4*m)) (hs : score t m = 0) :
    (m.divisors.card : ℝ)^2 ≤ ∑ χ : DirichletCharacter ℂ t, max 0 (-phase m χ) := by
  have hz : ∑ χ : DirichletCharacter ℂ t, phase m χ = 0 := by
    simpa only [score,Complex.re_sum,phase,Complex.zero_re] using congrArg Complex.re hs
  have h4 : IsUnit (-4 : ZMod t) := by
    have h := (ZMod.isUnit_iff_coprime 4 t).mpr (hc.of_dvd_right (Nat.dvd_mul_right _ _)).symm
    simpa using h.neg
  have hone : phase m (1 : DirichletCharacter ℂ t) = (m.divisors.card : ℝ)^2 := by
    have he : ∑ d ∈ m.divisors, (1 : DirichletCharacter ℂ t) d =
        ∑ _ ∈ m.divisors, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have h := (Nat.mem_divisors.mp hd).1
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime d t).mpr
        (hc.of_dvd_right (h.trans (Nat.dvd_mul_left _ _))).symm)
    unfold phase
    rw [he, MulChar.one_apply h4]
    simp [sq]
  let f := fun χ : DirichletCharacter ℂ t => max 0 (-phase m χ) + phase m χ
  have hnon : ∀ χ ∈ Finset.univ, 0 ≤ f χ := by
    intro χ _
    unfold f
    linarith only [le_max_right 0 (-phase m χ)]
  calc
    _ ≤ f 1 := by unfold f; rw [hone]; exact le_add_of_nonneg_left (le_max_left _ _)
    _ ≤ ∑ χ, f χ := Finset.single_le_sum hnon (Finset.mem_univ _)
    _ = _ := by unfold f; rw [Finset.sum_add_distrib,hz,add_zero]

theorem of_defect [NeZero t] (hp : p.Prime) (eq : p*t+1 = 4*q*m)
    (h : (∑ χ : DirichletCharacter ℂ t, max 0 (-phase m χ)) < (m.divisors.card : ℝ)^2) :
    Sol p := by
  have hc : t.Coprime (4*q*m) := by
    rw [← eq, add_comm, mul_comm p, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  apply solve hp eq
  intro hs
  exact (not_le.mpr h) (defect (hc.of_dvd_right ⟨q,by ring⟩) hs)

/-- At t=175 the entire divisor support of K has at most 32 of 120 units. -/
theorem example_534601 : Sol 534601 :=
  of_divisor (q:=13) (m:=1799138) (t:=175) (by norm_num) (by decide)
    (by decide) (D:=11*33946) (by decide) (by decide)

end ESC.Mixing
