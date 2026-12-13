module

public import ESC.Completion
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Finite part of the moving-offset argument. Each prime has three
possible exponents in the square. We count pairs of exponent vectors
with the same product by varying just one coordinate of the labels. -/
namespace ESC.Ternary
open Finset Fintype

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [CommGroup G] [DecidableEq G]

def value (x : I → G) (w : I → Fin 3) := ∏ i, x i ^ (w i).val

def hits {A : Type} [Fintype A] (f : A → G) (g : G) : ℕ :=
  ∑ a, if f a = g then 1 else 0

def collisions {A : Type} [Fintype A] (f : A → G) : ℕ :=
  ∑ a, ∑ b, if f a = f b then 1 else 0

omit [Fintype G] [DecidableEq G] in
private theorem shift (x : I → G) (w : I → Fin 3) (i : I) (g : G) :
    value (x * Pi.mulSingle i g) w = value x w * g ^ (w i).val := by
  simp only [value, Pi.mul_apply, mul_pow, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j hj
    simp [Pi.mulSingle_eq_of_ne hj]

private def same (a b : Fin 3) : ℕ := if a.val % 2 = b.val % 2 then 1 else 0

private theorem digit (h : ∀ a : G, hits (fun g : G => g^2) a ≤ 2)
    (A B : G) (a b : Fin 3) (hn : a ≠ b) :
    (∑ g : G, if A*g^a.val = B*g^b.val then 1 else 0 : ℕ) ≤ 1 + same a b := by
  have one (x y : G) : (∑ g : G, if x*g=y then 1 else 0 : ℕ) ≤ 1 := by
    simp [← eq_inv_mul_iff_mul_eq]
  have two (x y : G) : (∑ g : G, if x*g^2=y then 1 else 0 : ℕ) ≤ 2 := by
    simp only [← eq_inv_mul_iff_mul_eq]
    exact h _
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals norm_num [same]
  all_goals rw [Finset.card_filter]
  · simpa only [eq_comm] using one B A
  · simpa only [eq_comm] using two B A
  · exact one A B
  · simp only [pow_two, ← mul_assoc, mul_left_inj]
    simpa only [eq_comm] using one B A
  · exact two A B
  · simp only [pow_two, ← mul_assoc, mul_left_inj]
    exact one A B

private theorem pair (h : ∀ a : G, hits (fun g : G => g^2) a ≤ 2)
    (v w : I → Fin 3) :
    card G * (∑ x : I → G, if value x v = value x w then 1 else 0 : ℕ) ≤
      card (I → G) * (1 + (∏ i, same (v i) (w i)) +
        (if v = w then card G else 0)) := by
  by_cases hv : v = w
  · subst w
    simp only [↓reduceIte, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have key : ∃ i, v i ≠ w i ∧ same (v i) (w i) ≤ ∏ j, same (v j) (w j) := by
    by_cases he : ∀ i, (v i).val%2 = (w i).val%2
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      exact ⟨i,hi,by simp [same,he]⟩
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact ⟨i,fun e => hi (by rw [e]),by simp [same,hi]⟩
  obtain ⟨i,hi,he⟩ := key
  let F (x : I → G) : ℕ := if value x v = value x w then 1 else 0
  calc
    _ = ∑ g : G, ∑ x : I → G, F (x * Pi.mulSingle i g) := by
      have hg (g : G) : (∑ x : I → G, F (x * Pi.mulSingle i g)) = ∑ x, F x :=
        Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle i g : I → G)) F
      simp only [hg,sum_const,card_univ,smul_eq_mul,F]
    _ ≤ ∑ _x : I → G, (1 + (∏ j, same (v j) (w j)) + (if v=w then card G else 0)) := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      simp only [F, shift]
      exact (digit h (value x v) (value x w) _ _ hi).trans (by omega)
    _ = _ := by simp

private theorem parity_sum :
    (∑ v : I → Fin 3, ∑ w : I → Fin 3, ∏ i, same (v i) (w i)) = 5 ^ card I := by
  have h (v : I → Fin 3) :
      (∑ w : I → Fin 3, ∏ i, same (v i) (w i)) = ∏ i, ∑ b, same (v i) b :=
    (Fintype.prod_sum (fun i b => same (v i) b)).symm
  simp only [h]
  rw [← Fintype.prod_sum (fun (_ : I) (a : Fin 3) => ∑ b, same a b)]
  rw [show (∑ a, ∑ b, same a b) = 5 by decide]
  simp

theorem energy (h : ∀ a : G, hits (fun g : G => g^2) a ≤ 2) :
    (∑ x : I → G, card G * collisions (value x)) ≤
      card (I → G) * (9^card I + 5^card I + 3^card I * card G) := by
  simp only [collisions, Finset.mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ v : I → Fin 3,
      (∑ x : I → G, ∑ w : I → Fin 3, card G * (if value x v = value x w then 1 else 0 : ℕ)) =
      ∑ w : I → Fin 3, card G * ∑ x : I → G, (if value x v = value x w then 1 else 0 : ℕ)
      from fun _ => by rw [sum_comm]; simp_rw [Finset.mul_sum]]
  refine (sum_le_sum fun v _ => sum_le_sum fun w _ => pair h v w).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, parity_sum, Fintype.sum_ite_eq,
    sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← mul_pow]
  exact le_rfl

def missing {A : Type} [Fintype A] (f : A → G) : ℕ :=
  card G - (univ.image f).card

omit [CommGroup G] in
theorem deficit {A : Type} [Fintype A] (f : A → G) :
    card A ^ 2 * (card G + missing f) ≤ card G ^ 2 * collisions f := by
  let S := univ.image f
  have hm (a : A) (_ : a ∈ univ) : f a ∈ S := mem_image_of_mem _ (mem_univ _)
  have hh (g : G) : hits f g = ∑ a ∈ univ with f a = g, (1 : ℕ) := by
    rw [sum_filter]; rfl
  have hsum : ∑ g ∈ S, hits f g = card A := by
    simp_rw [hh]
    rw [sum_fiberwise_of_maps_to hm]; simp
  have hc : ∑ g ∈ S, hits f g ^ 2 = collisions f := by
    have h : ∑ g ∈ S, ∑ _a ∈ univ with f _a = g, hits f g = ∑ a, hits f (f a) :=
      sum_fiberwise_of_maps_to' hm (hits f)
    have hf : collisions f = ∑ a, hits f (f a) := by
      unfold collisions hits
      rw [sum_comm]
    rw [hf,← h]
    apply Finset.sum_congr rfl
    intro g _
    rw [sum_const,smul_eq_mul,sq]
    have he : hits f g = #{a | f a = g} := by rw [hh]; simp
    rw [he]
  have bound := sq_sum_le_card_mul_sum_sq (s:=S) (f:=hits f)
  rw [hsum,hc,Nat.cast_id] at bound
  have he : S.card + missing f = card G := Nat.add_sub_of_le (card_le_univ _)
  have hs : S.card * (card G + missing f) ≤ card G ^ 2 := by
    rw [← he]; nlinarith [Nat.zero_le (missing f ^ 2)]
  calc
    _ ≤ S.card * collisions f * (card G + missing f) := Nat.mul_le_mul_right _ bound
    _ = S.card * (card G + missing f) * collisions f := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hs

theorem average (h : ∀ a : G, hits (fun g : G => g^2) a ≤ 2) :
    9^card I * (∑ x : I → G, missing (value x)) ≤
      card (I → G) * card G * (5^card I + 3^card I * card G) := by
  have ha := sum_le_sum (s := univ) fun (x : I → G) _ => deficit (value x)
  simp only [Fintype.card_fun (α := I) (β := Fin 3), Fintype.card_fin,
    ← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at ha
  have hb := energy (I := I) h
  rw [← Finset.mul_sum] at hb
  have h9 : (3^card I)^2 = (9:ℕ)^card I := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [h9] at ha
  have hc := Nat.mul_le_mul_left (card G) hb
  rw [← mul_assoc, ← sq] at hc
  have hd := ha.trans hc
  simp only [Fintype.card_fun] at hd ⊢
  linarith only [hd]

variable {t p K : ℕ} [Fact t.Prime]

/-- At a prime offset the squaring fibers have size at most two. -/
theorem roots (a : (ZMod t)ˣ) : hits (fun g : (ZMod t)ˣ => g^2) a ≤ 2 := by
  simp only [hits,sum_boole,Nat.cast_id]
  by_cases ha : ∃ u : (ZMod t)ˣ, u^2 = a
  · obtain ⟨u,rfl⟩ := ha
    have hi : {v ∈ (univ : Finset (ZMod t)ˣ) | v^2 = u^2} ⊆ ({u,-u} : Finset (ZMod t)ˣ) := by
      intro v hv
      have he : (v : ZMod t)^2 = (u : ZMod t)^2 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, (mem_filter.mp hv).2]
      simp only [mem_insert,mem_singleton]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
      · exact .inl (Units.ext e)
      · exact .inr (Units.ext e)
    exact (card_le_card hi).trans (by simpa using card_insert_le u ({-u} : Finset (ZMod t)ˣ))
  · push Not at ha
    simp [ha]

/-- Read a word as an actual divisor with its multiplicities, then
complete the fraction at the given first denominator. -/
theorem complete (hp : p.Prime) (ho : 2 < p) (ht : t < p)
    (row : p+t = 4*K) (ht4 : t%4 = 3)
    (q : I → ℕ) (x : I → (ZMod t)ˣ) (hx : ∀ i, (x i : ZMod t) = q i)
    (budget : (∏ i, q i) ∣ K)
    (full : missing (value x) = 0) : Completes p K := by
  let c := (3*t-1)/4
  have he : 4*c+1 = 3*t := by unfold c; omega
  have hc : c.Coprime t := by
    have h : Nat.Coprime c (4*c+1) := by simp
    exact h.of_dvd_right (by rw [he]; exact dvd_mul_left ..)
  have hall : univ.image (value x) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ]
    exact Nat.sub_eq_zero_iff_le.mp full
  obtain ⟨w,_,hw⟩ := mem_image.mp (show ZMod.unitOfCoprime c hc ∈ univ.image (value x)
    by rw [hall]; exact mem_univ _)
  let d := ∏ i, q i ^ (w i).val
  have hd : d ∣ K*K := by
    have hq : d ∣ ∏ i, q i ^ 2 := prod_dvd_prod_of_dvd _ _ fun i _ =>
      pow_dvd_pow _ (by have := (w i).isLt; omega)
    rw [prod_pow,sq] at hq
    exact hq.trans (Nat.mul_dvd_mul budget budget)
  have hr : (d : ZMod t) = c := by
    calc
      _ = Units.coeHom (ZMod t) (value x w) := by
        unfold d value
        rw [Nat.cast_prod,map_prod]
        apply Finset.prod_congr rfl
        intro i _
        rw [Nat.cast_pow, map_pow]
        exact congrArg (fun z : ZMod t => z ^ (w i).val) (hx i).symm
      _ = _ := by rw [hw]; rfl
  refine (completes_iff_branch hp ho (by omega) (by omega)).mpr ⟨d,hd,.inr ?_⟩
  rw [show 4*K-p=t by omega]
  have eq := (ZMod.natCast_eq_natCast_iff ..).mp hr
  exact (((eq.mul_left 4).add_right 1).dvd_iff dvd_rfl).mpr (by rw [he]; exact dvd_mul_left ..)

end ESC.Ternary
