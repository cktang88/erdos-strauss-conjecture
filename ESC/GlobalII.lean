module

public import ESC.TwoShift
public import ESC.Remaining
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section

/-!
# Distinct forced primes in the Type II forms
-/

namespace ESC.GlobalII

open scoped NumberTheorySymbols
open Transfer TwoShift

variable {p d L i j q M z : ℕ}

/-- Negative character forces an odd number of negative factors, in
particular at least one. -/
private theorem negative_prime {n : ℕ} (hn : 0 < n) (he : J(n | p) = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ J(q | p) = -1 := by
  have h := jacobiSym.list_prod_left (l := n.primeFactorsList.map Nat.cast) (n := p)
  rw [List.map_map, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hn.ne'] at h
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (List.neg_one_mem_of_prod_eq_neg_one (h.symm.trans he))
  exact ⟨r,Nat.prime_of_mem_primeFactorsList hr,Nat.dvd_of_mem_primeFactorsList hr,e⟩

/-- An input-defined prime factor outside the small residue range. -/
theorem forced_prime (hp : p.Prime) (ho : Odd p)
    (hd : J(d | p) = -1) (hi : 0 < i) (hb : i < p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p+4*d*i^2 ∧ J(q | p) = -1 := by
  have hco : (i:ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.coprime_of_lt_prime hi.ne' hb hp).symm
  apply negative_prime (by have := hp.pos; omega)
  have h : J((p+4*d*i^2 : ℕ) | p) = J((4*d*i^2 : ℕ) | p) := by
    apply jacobiSym.mod_left'
    push_cast
    simp
  rw [h,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,
    jacobiSym.mul_left,hd,jacobiSym.sq_one' hco]
  norm_num [jacobiSym.at_four ho]

private theorem prime_outside (hp : p.Prime) (hd : 0 < d) (hdp : d < p)
    (hq : q.Prime) (hi : q ∣ p+4*d*i^2) : ¬ q ∣ d := by
  intro hv
  have hqP := (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv 4) (i^2))).mp hi
  obtain rfl := (Nat.dvd_prime hp).mp hqP |>.resolve_left hq.ne_one
  exact Nat.not_dvd_of_pos_of_lt hd hdp hv

/-- The same large prime cannot be reused between different indices. -/
theorem disjoint (hp : p.Prime) (hd : 0 < d) (hdp : d < p)
    (hq : q.Prime) (hq4 : 4 < q) (hij : i < j) (hb : i+j < q)
    (hi : q ∣ p+4*d*i^2) (hj : q ∣ p+4*d*j^2) : False := by
  have hqd := prime_outside hp hd hdp hq hi
  have eq : p+4*d*j^2 = p+4*d*i^2+4*d*((i+j)*(j-i)) := by
    have := Nat.sub_add_cancel hij.le
    linarith only [congrArg (· * (4*d*(i+j))) this]
  rw [eq] at hj
  have ha := (Nat.dvd_add_right hi).mp hj
  have hf := (hq.dvd_mul.mp ha).resolve_left fun h =>
    (hq.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by decide) hq4) hqd
  exact (hq.dvd_mul.mp hf).elim (Nat.not_dvd_of_pos_of_lt (by omega) hb)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- This works with composite z, including all multiples of the forced prime
that still divide the form. The same z also divides the complementary form. -/
theorem rescue (hp : (4*M+1).Prime) (hm : M%3 = 0)
    (hd : 0 < d) (hi : 0 < i)
    (hz : z ∣ 4*M+1+4*d*i^2) (hmod : 4*d*i ∣ z+1) :
    QuickII M ∧ ∃ b : ℕ, 0 < b ∧ z ∣ 4*(4*M+1)*(d*b^2)+1 := by
  obtain ⟨b,hb⟩ := hmod
  have hb' := Nat.pos_of_mul_pos_left (show 0 < 4*d*i*b by omega)
  have hh : 0 < d*i*b := by positivity
  have he : 4*(d*i*b)-1 = z := by
    rw [show 4*(d*i*b) = z+1 by rw [hb]; ring]
    omega
  have eq : (d*i*b)^2 = (d*i^2)*(d*b^2) := by ring
  have hit : DualAt M (d*i*b) (d*i^2) := by
    refine ⟨⟨_,eq⟩,?_⟩
    rw [he,← mul_assoc 4]
    exact hz
  have hf := ((factor_iff_dual hh eq).mpr hit).2
  rw [he] at hf
  obtain ⟨j,hj,hjm,hf',_⟩ := dual_to_fixed hh hit
  exact ⟨(residual_shortII_iff hp hm).mp ((fixed_iff_shortII hp).mp ⟨j,_,hj,hjm,hf'⟩),
    b,hb',hf⟩

/-- Every successful divisor has negative character. It therefore contains
some forced prime, though a preselected negative prime may be absent. -/
theorem rescue_negative (hp : p%4 = 1) (hd : 0 < d) (hi : 0 < i)
    (hz : z ∣ p+4*d*i^2) (hmod : 4*d*i ∣ z+1) :
    J(z | p) = -1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ z ∧ J(q | p) = -1 := by
  have hzd := dvd_trans (Nat.dvd_mul_right (4*d) i) hmod
  have hzi : 4*i ∣ z+1 := dvd_trans (by rw [mul_right_comm]; exact Nat.dvd_mul_right _ _) hmod
  have h4 := dvd_trans (Nat.dvd_mul_right 4 d) hzd
  have ho := Nat.odd_iff.mpr (by omega : z%2 = 1)
  have e : J(p | z) = J(-(4*(d:ℤ)*i^2) | z) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(4*(d:ℤ)*i^2) - p = -((p:ℤ)+4*d*i^2) by ring,dvd_neg]
    exact_mod_cast hz
  have hn : J(z | p) = -1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp ho,e,jacobiSym.neg _ ho,
      ZMod.χ₄_nat_three_mod_four (by omega),jacobiSym.mul_left,jacobiSym.mul_left,
      jacobiSym.at_four ho,jacobi_of_neg_one hd hzd,jacobiSym.pow_left,jacobi_of_neg_one hi hzi]
    norm_num
  exact ⟨hn,negative_prime (by omega) hn⟩

/-- Complete failure forces one distinct nonresidue prime for every
positive 2i < L. No divisor of its cofactor can repair the congruence. -/
theorem simultaneous (hp : (4*M+1).Prime) (hm : M%3 = 0)
    (hn : ¬ QuickII M) (hd : 0 < d) (hdp : d < 4*M+1) (hj : J(d | 4*M+1) = -1)
    (_hl : 4 < L) (hlp : L ≤ 4*M+1)
    (hsmall : ∀ q : ℕ, q.Prime → ¬ q ∣ d → J(q | 4*M+1) = -1 → L ≤ q) :
    ∃ f : ℕ → ℕ, (∀ i, 0 < i → 2*i < L →
      (f i).Prime ∧ L ≤ f i ∧ J(f i | 4*M+1) = -1 ∧ f i ∣ 4*M+1+4*d*i^2 ∧
      ∀ c, f i*c ∣ 4*M+1+4*d*i^2 → ¬ 4*d*i ∣ f i*c+1) ∧
      ∀ i j, 0 < i → i < j → 2*j < L → f i ≠ f j := by
  have h (i : ℕ) : ∃ q, 0 < i → 2*i < L →
      Nat.Prime q ∧ q ∣ 4*M+1+4*d*i^2 ∧ J(q | 4*M+1) = -1 := by
    by_cases hb : 0 < i ∧ 2*i < L
    · obtain ⟨q,hq⟩ := forced_prime hp (Nat.odd_iff.mpr (by omega)) hj hb.1 (by omega)
      exact ⟨q,fun _ _ => hq⟩
    exact ⟨1,by intros; omega⟩
  choose f hf using h
  refine ⟨f,?_,?_⟩
  · intro i hi hb
    obtain ⟨hq,hdiv,hneg⟩ := hf i hi hb
    exact ⟨hq,hsmall _ hq (prime_outside hp hd hdp hq hdiv) hneg,hneg,hdiv,fun _ hc hh => hn (rescue hp hm hd hi hc hh).1⟩
  intro i j hi hij hb eq
  obtain ⟨hq,hdiv,hneg⟩ := hf i hi (by omega)
  have := hsmall _ hq (prime_outside hp hd hdp hq hdiv) hneg
  exact disjoint hp hd hdp hq (by omega) hij (by omega) hdiv (eq.symm ▸ (hf j (by omega) hb).2.1)

end ESC.GlobalII
