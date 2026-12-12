module

public import ESC.TypeII
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

/-!
# A joint obstruction to truncating two certificate parameters

For arbitrarily large *solvable* primes 1 modulo 840, every Type II
certificate has large s, and every Type I certificate has large d.
These are different parameters. The pair (u,a) may still be (1,1).
-/

namespace ESC

/-- A Type II witness cannot divide n−1. -/
theorem typeII_avoid_one {n u a s : ℕ}
    (hu : 0 < u) (ha : 0 < a) (hs : s ∣ a*n+u) (hd : 4*u*a ∣ s+1) :
    ¬ n ≡ 1 [MOD s] := by
  intro h
  have hsu := (((h.mul_left a).add_right u).dvd_iff (dvd_refl s)).mp hs
  have hle := Nat.le_of_dvd (by positivity : 0 < a*1+u) hsu
  have hge := Nat.le_of_dvd (by positivity : 0 < s+1) hd
  linarith only [hle, hge, Nat.le_mul_of_pos_right u ha, Nat.le_mul_of_pos_left a hu, hu, ha]

/-- If s = −1 modulo 4d then the Jacobi symbol (d/s) equals one.
Use periodicity in the denominator and the representative t = 4d−1,
where 4d is visibly a square modulo t. -/
private theorem jacobi_of_neg_one {d s : ℕ} (hd : 0 < d) (hdv : 4*d ∣ s+1) :
    jacobiSym d s = 1 := by
  let t := 4*d-1
  have ht : t+1 = 4*d := by unfold t; omega
  have hsodd : Odd s := by
    have h₄ : 4 ∣ s+1 := dvd_trans (Nat.dvd_mul_right _ _) hdv
    rw [Nat.odd_iff]; omega
  have htodd : Odd t := Nat.odd_iff.mpr (by omega)
  have he : s ≡ t [MOD 4*d] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [ht]
    exact (Nat.mod_eq_zero_of_dvd hdv).trans (Nat.mod_self _).symm
  have h4 : 4*d ≡ 1 [MOD t] := by
    rw [← ht]
    exact Nat.add_mod_left _ _
  have h4' : jacobiSym (4*(d : ℤ)) t = jacobiSym 1 t := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show (4*d) % t = 1 % t from h4)
  rw [jacobiSym.mul_left, jacobiSym.at_four htodd, one_mul, jacobiSym.one_left] at h4'
  rw [jacobiSym.mod_right' d hsodd, show s % (4*d) = t % (4*d) from he,
    ← jacobiSym.mod_right' d htodd, h4']

/-- The Type I coefficient d cannot have 4d dividing p−1. The proof works for
composite s as well as prime s. -/
theorem typeI_avoid_one {p u a d s : ℕ} (hp : p.Prime)
    (hu : 0 < u) (ha : 0 < a) (hs : s ∣ a*p+u) (hd : s+p = 4*u*a*d) :
    ¬ p ≡ 1 [MOD 4*d] := by
  intro hc
  have hp' := hp.pos
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by rw [← hd]; positivity)
  have hds : 4*d ∣ s+1 :=
    ((hc.add_left s).dvd_iff (dvd_refl _)).mp ⟨u*a, by rw [hd]; ring⟩
  have h₄ : 4 ∣ s+1 := dvd_trans (Nat.dvd_mul_right _ _) hds
  have hsodd : Odd s := Nat.odd_iff.mpr (by omega)
  obtain ⟨v, hv⟩ := hs
  have hv' := Nat.pos_of_mul_pos_left (show 0 < s*v by rw [← hv]; positivity)
  have he : 4*u*a*d*v = a*p+u+p*v := by rw [← hd, add_mul, hv]
  have hup : u < p := by
    have hav : a ≤ a*v := Nat.le_mul_of_pos_right a hv'
    have hva : v ≤ a*v := Nat.le_mul_of_pos_left v ha
    have havd : a*v ≤ a*v*d := Nat.le_mul_of_pos_right _ hd'
    have h1 : 0 < a*v*d := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := a*v*d)
    linarith only [he, Nat.mul_le_mul_right p hav, Nat.mul_le_mul_right p hva,
      Nat.mul_le_mul_right p havd, Nat.mul_le_mul_right u (show 1 ≤ a*v*d from h1),
      show 0 < p*a*v*d by positivity]
  have hcop : p.Coprime s := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hps
    apply Nat.not_dvd_of_pos_of_lt hu hup
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left p a)).mpr (hv.symm ▸
      Nat.dvd_mul_right_of_dvd hps v)
  have hrel : s ∣ p^2+4*u^2*d := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right s p)).mpr
    exact ⟨v*(4*u*d), by
      linarith only [congrArg (fun m => m*p) hd, congrArg (fun m => m*(4*u*d)) hv]⟩
  have hj : jacobiSym (4*(u:ℤ)^2*d) s = jacobiSym (-((p:ℤ)^2)) s := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add, add_comm]
    exact_mod_cast hrel
  have hpg : (p:ℤ).gcd s = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_four hsodd, jacobiSym.pow_left,
    jacobi_of_neg_one hd' hds, jacobiSym.neg _ hsodd, jacobiSym.sq_one' hpg,
    ZMod.χ₄_nat_three_mod_four (by omega : s % 4 = 3)] at hj
  linarith only [hj, sq_nonneg (jacobiSym u s)]

/-- For each cutoff J, arbitrarily large primes in the hardest progression
pass both tests at the single pair (1,1), yet every Type II modulus and
every Type I coefficient exceed J. No GRH or bound on the least prime in an
arithmetic progression is used. -/
theorem unbounded_sieve_parameters (J N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧ p ≡ 1 [MOD 840 * J.factorial] ∧ Sol p ∧
      (∃ q : ℕ, q ∣ p+1 ∧ 4 ∣ q+1 ∧ 4 ∣ q+p) ∧
      (∀ u a s : ℕ, 0 < u → 0 < a → s ∣ a*p+u → 4*u*a ∣ s+1 → J < s) ∧
      (∀ u a s d : ℕ, 0 < u → 0 < a → s ∣ a*p+u → s+p = 4*u*a*d → J < d) := by
  let L := 840*J.factorial
  have hL : 840 ≤ L := by
    unfold L
    exact Nat.le_mul_of_pos_right _ J.factorial_pos
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 3 ≤ L by omega)
  let q := t+2
  let r := 1+L*t
  have hqr : q ∣ r+1 := ⟨t+1, by unfold q r; rw [ht]; ring⟩
  have hrq : r.Coprime q :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)).coprime_dvd_right hqr
  have hrL : r.Coprime L := by unfold r; simp
  have hLq : 0 < L*q := by unfold q; positivity
  obtain ⟨p, hN, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq N hLq.ne' (hrL.mul_right hrq)
  have hpL : p ≡ 1 [MOD L] := by
    apply (hc.of_dvd (Nat.dvd_mul_right L q)).trans
    unfold r Nat.ModEq
    simp
  have hpq : q ∣ p+1 :=
    (((hc.of_dvd (Nat.dvd_mul_left q L)).add_right 1).dvd_iff (dvd_refl _)).mpr hqr
  have h840 : p % 840 = 1 := hpL.of_dvd (Nat.dvd_mul_right _ _)
  have hq₄ : 4 ∣ q+1 := by
    rw [show q+1 = L by unfold q; omega]
    exact dvd_trans (by decide : 4 ∣ 840) (Nat.dvd_mul_right _ _)
  have hq₄' : 4 ∣ q+p := by omega
  have hsol : Sol p := sol_of_sieve hp.pos
    ⟨1, 1, q, by decide, by decide, by simpa using hpq, Or.inl (by simpa using hq₄)⟩
  refine ⟨p, hp, hN, h840, hpL, hsol, ⟨q, hpq, hq₄, hq₄'⟩, ?_, ?_⟩
  · intro u a s hu ha hs hd
    by_contra! hle
    have hs' := Nat.pos_of_dvd_of_pos hs (show 0 < a*p+u by positivity)
    exact typeII_avoid_one hu ha hs hd
      (hpL.of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_factorial hs' hle) _))
  · intro u a s d hu ha hs hd
    by_contra! hle
    have hp' := hp.pos
    have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by rw [← hd]; positivity)
    exact typeI_avoid_one hp hu ha hs hd
      (hpL.of_dvd (Nat.mul_dvd_mul (by decide : 4 ∣ 840) (Nat.dvd_factorial hd' hle)))

end ESC
