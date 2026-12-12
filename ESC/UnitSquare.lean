module

public import ESC.PairBound

@[expose] public section

/-! A branch excluded from the Salez G7 statement in Adeel-19U's
Challenge.lean. The arguments here require no imported sieve theorem. -/

namespace ESC

open scoped NumberTheorySymbols

def UnitSquare (p m : ℕ) : Prop := ∃ z : ℕ, z.Coprime m ∧ z*z ≡ p [MOD m]

/-- A square class at a modulus containing all small odd primes
precludes small negative Jacobi symbols, including composite numerators. -/
theorem UnitSquare.small_symbol {m p L : ℕ} (h : UnitSquare p m)
    (hm : p%8 = 1) (hL : ∀ q : ℕ, q.Prime → q < L → q ∣ m)
    {d : ℕ} (hd : 0 < d) (hl : d < L) : J(d | p) = 1 := by
  obtain ⟨z,hz,he⟩ := h
  have prod := jacobiSym.list_prod_left (l := d.primeFactorsList.map Nat.cast) (n := p)
  rw [List.map_map, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hd.ne'] at prod
  rw [prod]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  change J(q | p) = 1
  have hprime := Nat.prime_of_mem_primeFactorsList hq
  have hdiv := hL q hprime ((Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactorsList hq)).trans_lt hl)
  rcases hprime.eq_two_or_odd' with rfl | ho
  · rw [Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (show p%4 = 1 by omega) ho,
    jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (he.of_dvd hdiv).symm),
    Nat.cast_mul,← sq,jacobiSym.pow_left]
  apply jacobiSym.sq_one
  rw [Int.gcd_natCast_natCast]
  exact hz.of_dvd_right hdiv

/-- Conditional only on membership in this explicitly defined residue class,
and on the missing-case hypotheses. -/
theorem sol_iff_g7_pair {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) (hg : UnitSquare p 892371480) :
    Sol p ↔ ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ u.Coprime a ∧ 58*u*a < p ∧ ¬ u*a ∣ p/4 ∧
      19 ≤ s ∧ s < p ∧ s ∣ a*p+u ∧ 4*u*a ∣ s+p := by
  constructor
  · intro h
    obtain ⟨u,a,s,hu,ha,hc,_,hb,hs,hlt,⟨v,hv⟩,hd⟩ := (sol_iff_pairHit hp hr hn).mp h
    have hsmall : ∀ q : ℕ, q.Prime → q < 29 → q ∣ 892371480 := by
      intro q hq hq'
      interval_cases q <;> revert hq <;> decide +kernel
    have h8 := hr.mod_eight
    have hbound := linear_pair_bound hp (by omega) (by omega : 0 < s) hlt
      hv.symm hd (L := 29) (fun _ => hg.small_symbol h8 hsmall)
    exact ⟨u,a,s,hu,ha,hc,hbound,hb,hs,hlt,⟨v,hv⟩,hd⟩
  · rintro ⟨u,a,s,hu,ha,_,_,_,_,_,hdiv,hd⟩
    exact sol_of_sieve_divisor hp.pos hu ha (dvd_refl p) hdiv hd

end ESC
