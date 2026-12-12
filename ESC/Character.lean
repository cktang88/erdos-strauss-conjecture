module

public import ESC.Completion
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

/-!
# Character obstruction for a prescribed denominator

The same argument gives a prime-factor filter for primes and a different
obstruction for their squares. See research/Character.md.
-/

namespace ESC

open scoped NumberTheorySymbols

private theorem negative_factor {b t : ℕ} (h : J(b | t) = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b ∧ J(q | t) = -1 := by
  have hb : b ≠ 0 := by
    rintro rfl
    by_cases h₀ : 1 < t
    · simp [jacobiSym.zero_left h₀] at h
    interval_cases t <;> simp at h
  have hp : (b.primeFactorsList.map (fun i : ℕ => J(i | t))).prod = -1 := by
    have he := jacobiSym.list_prod_left (l := b.primeFactorsList.map Nat.cast) (n := t)
    rw [List.map_map, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hb] at he
    exact he.symm.trans h
  obtain ⟨q,hq,hq'⟩ := List.mem_map.mp (List.neg_one_mem_of_prod_eq_neg_one hp)
  exact ⟨q,Nat.prime_of_mem_primeFactorsList hq,Nat.dvd_of_mem_primeFactorsList hq,hq'⟩

private theorem symbol_shift {n x t : ℕ} (he : n + t = 4*x) (ht : Odd t) :
    J(n | t) = J(x | t) := by
  have hmod : J(n | t) = J((4:ℤ)*x | t) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show (4:ℤ)*x - n = t by omega]
  rw [hmod, jacobiSym.mul_left, jacobiSym.at_four ht, one_mul]

/-- Every admissible coprime shift has a nonresidue among the prime factors of n*x. -/
theorem prime_factor_at_shift {n x t : ℕ} (hn : n % 4 = 1) (he : n + t = 4*x)
    (hc : n.Coprime t) (hs : Completes n x) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n*x ∧ J(q | t) = -1 := by
  have ht4 : t % 4 = 3 := by omega
  have ht : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨_,d,e,hde,hd,_⟩ := (completes_iff_pair (by omega) (by omega)).mp hs
  rw [show 4*x-n = t by omega] at hd
  have hJ : J(d | t) = J(-((n:ℤ)*x) | t) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -((n:ℤ)*x) - d = -((d:ℤ) + n*x) by ring, dvd_neg]
    exact_mod_cast hd
  have hh : Int.gcd n t = 1 := by rw [Int.gcd_natCast_natCast]; exact hc
  rw [jacobiSym.neg _ ht, ZMod.χ₄_nat_three_mod_four ht4, jacobiSym.mul_left,
    ← symbol_shift he ht, ← sq, jacobiSym.sq_one hh, mul_one] at hJ
  obtain ⟨q,hq,hqd,hneg⟩ := negative_factor hJ
  exact ⟨q,hq,or_self_iff.mp (hq.dvd_mul.mp (hde ▸ (dvd_mul_of_dvd_left hqd e))),hneg⟩

/-- Reciprocity transfers a negative character at the shift to a prime factor of x. -/
private theorem transfer_symbol {n x t q : ℕ} (hn : n % 8 = 1) (he : n + t = 4*x)
    (hq : q.Prime) (hd : q ∣ x) (hj : J(q | t) = -1) :
    Odd q ∧ J(n | q) = -1 := by
  have ht4 : t % 4 = 3 := by omega
  have ht : Odd t := Nat.odd_iff.mpr (by omega)
  rcases hq.eq_two_or_odd' with rfl | ho
  · obtain ⟨k,rfl⟩ := hd
    have h8 : t % 8 = 7 := by omega
    rw [Nat.cast_ofNat, jacobiSym.at_two ht, ZMod.χ₈_nat_eq_if_mod_eight] at hj
    split_ifs at hj; omega
  have hmod : J(n | q) = J(-(t : ℤ) | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(t:ℤ) - n = -((n:ℤ) + t) by ring, dvd_neg]
    exact_mod_cast (show q ∣ n+t by rw [he]; exact dvd_mul_of_dvd_right hd _)
  refine ⟨ho, ?_⟩
  rw [hmod, jacobiSym.neg _ ho]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul, ← jacobiSym.quadratic_reciprocity_one_mod_four h ht, hj]
  · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul,
      ← jacobiSym.quadratic_reciprocity_three_mod_four h ht4, hj]

/-- If p is prime and 1 mod 8, every completable x below p has an odd
prime divisor which is a quadratic nonresidue modulo p. -/
theorem nonresidue_factor {p x : ℕ} (hp : p.Prime) (hm : p % 8 = 1)
    (hx : 0 < x) (hlt : x < p) (hs : Completes p x) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ x ∧ J(q | p) = -1 := by
  let t := 4*x-p
  have hpx := ((completes_iff_pair hp.pos hx).mp hs).1
  have he : p + t = 4*x := by unfold t; omega
  have ht : Odd t := Nat.odd_iff.mpr (by omega)
  have h4 : p % 4 = 1 := by omega
  have hp4 : 4 < p := by have := hp.two_le; omega
  have hc : p.Coprime t := by
    rw [← Nat.coprime_self_add_right, he, hp.coprime_iff_not_dvd]
    exact fun hd => (hp.dvd_mul.mp hd).elim
      (fun h => hp4.not_ge (Nat.le_of_dvd (by decide) h))
      (fun h => hlt.not_ge (Nat.le_of_dvd hx h))
  obtain ⟨r,hr,hd,hj⟩ := prime_factor_at_shift h4 he hc hs
  have hfactor : ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ J(q | t) = -1 := by
    rcases hr.dvd_mul.mp hd with hd' | hd'
    · have hrp := (Nat.dvd_prime hp).mp hd' |>.resolve_left hr.ne_one
      rw [hrp, symbol_shift he ht] at hj
      exact negative_factor hj
    · exact ⟨r,hr,hd',hj⟩
  obtain ⟨q,hq,hqx,hqj⟩ := hfactor
  obtain ⟨ho,hneg⟩ := transfer_symbol hm he hq hqx hqj
  exact ⟨q,hq,ho,hqx, (jacobiSym.quadratic_reciprocity_one_mod_four h4 ho).symm.trans hneg⟩

/-- On the square input, it is p itself which must have negative symbol
at the offset. Compare Pyle, Lemma 2 and Liu, Proposition 3. -/
theorem square_shift_symbol {p x t : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : p^2 + t = 4*x) (hc : p.Coprime t) (hs : Completes (p^2) x) :
    J(p | t) = -1 := by
  have hn : p^2 % 8 = 1 := by
    have h2 := Nat.odd_iff.mp ho
    rw [Nat.pow_mod]
    have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases h with h|h|h|h <;> rw [h]
  obtain ⟨q,hq,hd,hj⟩ := prime_factor_at_shift (by omega) he (hc.pow_left 2) hs
  rcases hq.dvd_mul.mp hd with h | h
  · have heq := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
    exact heq ▸ hj
  · have hneg := (transfer_symbol hn he hq h hj).2
    rw [Nat.cast_pow, jacobiSym.pow_left] at hneg
    have hnn := sq_nonneg J(p | q)
    omega

end ESC
