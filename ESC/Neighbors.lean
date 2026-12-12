module

public import ESC.Remainder

@[expose] public section

/-! Subtracting the two neighboring forms gives an exact third factorization.
The whole cofactor admits a test without factoring either integer. -/

namespace ESC.Neighbors

variable {M j k r u : ℕ}

/-- Keep the common factors in the two raw forms until after subtraction.
The lower and upper cofactors are respectively p-k and p+k+1. -/
theorem neighbors (hM : M = j*k+r) (hr : r < j) (hj : 0 < j) :
    (4*j-1)*k+(4*r+1)+k = 4*M+1 ∧
    (4*j+1)*(k+1) = 4*(j-r)-1+(4*M+1+k+1) := by
  constructor
  · linarith only [hM,congrArg (· * k) (show 4*j-1+1 = 4*j by omega)]
  · linarith only [hM,show 4*(j-r)-1+4*r+1 = 4*j by omega]

/-- Use the difference of the raw forms when its new coefficient is positive. -/
theorem factor (hM : M = j*k+r) (hu : u+4*r+1 = 2*j) :
    4*M+1+u = 2*j*(2*k+1) := by
  linarith

theorem solve {e t : ℕ} (hM : M = j*k+r) (hu : u+4*r+1 = 2*j)
    (he : e ∣ j) (ht : t ∣ 2*k+1)
    (hs : 4*u ∣ e*t+(4*M+1) ∨ 4*u ∣ e*t+1) : Sol (4*M+1) := by
  have hdiv : e*t ∣ 1*(4*M+1)+u := by
    rw [one_mul,factor hM hu,mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul he ht) _
  have hpos : 0 < u := by omega
  rcases hs with h|h
  · exact sol_of_sieve_divisor (by omega) hpos (by decide : 0 < 1)
      (dvd_refl _) hdiv (by simpa using h)
  · exact sol_of_sieve_divisor (by omega) hpos (by decide : 0 < 1)
      (one_dvd _) hdiv (by simpa using h)

/-- The full cofactor gives Type I exactly when the quotient is odd
and the residual coefficient divides the successor of twice the index. -/
theorem full_iff (hp : (4*M+1).Prime) (hM : M = j*k+r)
    (hk : 0 < k) (hu : u+4*r+1 = 2*j) :
    4*u ∣ 2*k+1+(4*M+1) ↔ k%2 = 1 ∧ u ∣ 2*j+1 := by
  have h := factor hM hu
  have iff : u ∣ 2*k+1+(4*M+1) ↔ u ∣ 2*j+1 := by
    have hc : u.Coprime (2*k+1) := by
      have hdiv : 2*k+1 ∣ 4*M+1+u := ⟨2*j,h.trans (mul_comm ..)⟩
      have hc'' : Nat.Coprime (4*M+1+u) u := by
        have hu₀ : 0 < u := by omega
        have hu₁ : u < 4*M+1 := by
          have := Nat.le_mul_of_pos_right j hk
          omega
        exact Nat.coprime_add_self_left.mpr
          (Nat.coprime_of_lt_prime hu₀.ne' hu₁ hp)
      exact (hc''.of_dvd_left hdiv).symm
    rw [Nat.dvd_add_iff_left (dvd_refl u),
      show 2*k+1+(4*M+1)+u = (2*j+1)*(2*k+1) by linarith,
      hc.dvd_mul_right]
  constructor
  · intro hd
    have h4 := dvd_trans (Nat.dvd_mul_right 4 u) hd
    exact ⟨by omega,iff.mp (dvd_trans (Nat.dvd_mul_left u 4) hd)⟩
  · rintro ⟨hk,hd⟩
    have hc : Nat.Coprime 4 u :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : u % 2 = 1))).pow_left 2
    exact hc.mul_dvd_of_dvd_of_dvd (by omega) (iff.mpr hd)

/-- Test either branch at the full cofactor using just two divisions. -/
theorem full_solve (hp : (4*M+1).Prime) (hM : M = j*k+r)
    (hk : 0 < k) (hu : u+4*r+1 = 2*j)
    (h : (k%2 = 1 ∧ u ∣ 2*j+1) ∨ 2*u ∣ k+1) : Sol (4*M+1) := by
  apply solve hM hu (one_dvd _) (dvd_refl (2*k+1))
  rw [one_mul]
  rcases h with h|h
  · exact Or.inl ((full_iff hp hM hk hu).mpr h)
  · right
    obtain ⟨d,hd⟩ := h
    exact ⟨d, by linarith⟩

/-- In the absence of Type II, no such quotient can be -1 modulo twice u. -/
theorem blocked (hp : (4*M+1).Prime) (hm : M%3 = 0) (hn : ¬ QuickII M)
    (hM : M = j*k+r) (hu : u+4*r+1 = 2*j) : ¬ 2*u ∣ k+1 := by
  rintro ⟨d,hd⟩
  apply hn
  apply Linear.quick_of_divisor (y := 2*k+1) hp hm (show 0 < u by omega) (by decide : 0 < 1)
  · rw [one_mul,factor hM hu]
    exact Nat.dvd_mul_left _ _
  · exact ⟨d,by linarith⟩

/-- Every Type I witness on the a=1 line with odd u > 1 and the
larger divisor s is obtained at the canonical index v/2. -/
theorem recover {s v : ℕ} (hp : (4*M+1).Prime) (hu : 1 < u) (ho : Odd u)
    (hs : s < 4*M+1) (hv : v < s) (hf : 4*M+1+u = s*v)
    (hd : 4*u ∣ s+(4*M+1)) :
    ∃ j k r : ℕ, M = j*k+r ∧ 0 < r ∧ 2*r < j ∧ j^2 ≤ M ∧
      u+4*r+1 = 2*j ∧ s = 2*k+1 ∧ v = 2*j ∧ k%2 = 1 ∧ u ∣ 2*j+1 := by
  have h₄ := dvd_trans (Nat.dvd_mul_right 4 u) hd
  have hu₂ := Nat.odd_iff.mp ho
  obtain ⟨k,hk⟩ : Odd s := Nat.odd_iff.mpr (by omega)
  have he : Even v := by
    by_contra h
    have hvo : Odd v := Nat.odd_iff.mpr (by rw [Nat.even_iff] at h; omega)
    have := Nat.odd_iff.mp ((show Odd s from ⟨k,hk⟩).mul hvo)
    omega
  obtain ⟨j,hj⟩ := he
  have hsp := Nat.coprime_of_lt_prime (show s ≠ 0 by omega) hs hp
  have hcop : u.Coprime s := by
    have hdu := dvd_trans (Nat.dvd_mul_left u 4) hd
    exact ((Nat.coprime_self_add_right.mpr hsp.symm).of_dvd_right hdu).symm
  have hsum : u ∣ v+1 := by
    apply hcop.dvd_of_dvd_mul_left
    rw [show s*(v+1) = s+(4*M+1)+u by linarith]
    exact Nat.dvd_add (dvd_trans (Nat.dvd_mul_left u 4) hd) (dvd_refl _)
  have hlarge : u+1 < v := by
    obtain ⟨d,hd'⟩ := hsum
    by_cases h1 : d = 1
    · rw [h1,mul_one] at hd'
      obtain ⟨b,hb⟩ := hd
      have heq : u*s = u*(4*b+1) := by linarith [congrArg (s * ·) hd']
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) heq
      omega
    have hd0 : 0 < d := Nat.pos_of_mul_pos_left (show 0 < u*d by omega)
    have := Nat.mul_le_mul_left u (show 2 ≤ d by omega)
    omega
  have ident : 4*M+1+u = 4*(j*k)+2*j := by rw [hf,hk,hj];ring
  have hjk : j ≤ k := by omega
  let r := M-j*k
  have hM : M = j*k+r := by unfold r; omega
  have hrel : u+4*r+1 = 2*j := by omega
  have hcut : j^2 ≤ M := by rw [sq]; exact (Nat.mul_le_mul_left j hjk).trans (by omega)
  exact ⟨j,k,r,hM,by omega,by omega,hcut,hrel,hk,by omega,by omega,by rwa [show 2*j=v by omega]⟩

/-- At the whole cofactor different indices give different divisors.
The square-root restriction matters. -/
theorem unique_index {j' k' r' : ℕ}
    (h : M = j*k+r) (hr : r < j) (hw : j^2 ≤ M)
    (h' : M = j'*k'+r') (hr' : r' < j') (hw' : j'^2 ≤ M)
    (he : 2*k+1 = 2*k'+1) : j = j' := by
  have e : k' = k := by omega
  subst k'
  have small (i t : ℕ) (hi : M = i*k+t) (ht : t < i) (hcut : i^2 ≤ M) : i ≤ k := by
    by_contra! hlt
    have hh := Nat.mul_le_mul_left i (show k+1 ≤ i by omega)
    rw [mul_add,mul_one,← sq] at hh
    omega
  have hj := small _ _ h hr hw
  have hj' := small _ _ h' hr' hw'
  rcases lt_trichotomy j j' with lt | eq | gt
  · have := Nat.mul_le_mul_right k (show j+1 ≤ j' by omega)
    rw [add_mul,one_mul] at this
    omega
  · exact eq
  · have := Nat.mul_le_mul_right k (show j'+1 ≤ j by omega)
    rw [add_mul,one_mul] at this
    omega

/-- This branch needs no primality assumption. -/
theorem quotient_solve (hM : M = j*k+r) (hu : u+4*r+1 = 2*j)
    (h : 2*u ∣ k+1) : Sol (4*M+1) := by
  apply solve hM hu (one_dvd _) (dvd_refl (2*k+1))
  obtain ⟨d,hd⟩ := h
  exact Or.inr ⟨d,by linarith⟩

/-- The full cofactor covers the four simultaneous misses and the
earlier example with no linear hit at a product dividing M. -/
theorem examples :
    Sol 729242089 ∧ Sol 1232993689 ∧ Sol 1642843129 ∧
    Sol 2494340809 ∧ Sol 16267729 := by
  exact ⟨quotient_solve (M := 182310522) (j := 37) (k := 4927311) (r := 15) (u := 13)
      (by decide) (by decide) (by decide),
    quotient_solve (M := 308248422) (j := 31) (k := 9943497) (r := 15) (u := 1)
      (by decide) (by decide) (by decide),
    quotient_solve (M := 410710782) (j := 172) (k := 2387853) (r := 66) (u := 79)
      (by decide) (by decide) (by decide),
    quotient_solve (M := 623585202) (j := 917) (k := 680027) (r := 443) (u := 61)
      (by decide) (by decide) (by decide),
    quotient_solve (M := 4066932) (j := 538) (k := 7559) (r := 190) (u := 315)
      (by decide) (by decide) (by decide)⟩

end ESC.Neighbors
