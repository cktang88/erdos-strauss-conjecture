module

public import ESC.PairBound

@[expose] public section

/-! Factoring a linear form from a Euclidean division of M. -/

namespace ESC.Remainder

variable {M j k r g u a s : ℕ}

/-- One can generate both smaller factors before choosing the divisor.
The intended g is gcd (4*j-1) (4*r+1), but any common factor suffices. -/
theorem factor (hM : M = j*k+r) (ha : a*g+1 = 4*j) (hu : u*g = 4*r+1) :
    a*(4*M+1)+u = 4*(j*(a*k+u)) := by
  rw [hM]
  linarith only [congrArg (u * ·) ha,congrArg (a * ·) hu]

/-- The resulting sufficient condition is uniform in the quotient and remainder.
For r=0, g=1 it includes the linear form (4j-1)p+1 with j dividing M. -/
theorem solve {e t : ℕ} (hM : M = j*k+r) (ha : a*g+1 = 4*j)
    (hu : u*g = 4*r+1) (he : e ∣ j) (ht : t ∣ a*k+u)
    (hs : 4*u*a ∣ e*t+(4*M+1) ∨ 4*u*a ∣ e*t+1) : Sol (4*M+1) := by
  have hua : 0 < u := Nat.pos_of_mul_pos_right (show 0 < u*g by omega)
  have haa : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*g by omega)
  have hd : e*t ∣ a*(4*M+1)+u := by
    rw [factor hM ha hu]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul he ht) _
  rcases hs with hs|hs
  · exact sol_of_sieve_divisor (by omega) hua haa (dvd_refl _) hd hs
  · exact sol_of_sieve_divisor (by omega) hua haa (one_dvd _) hd hs

/-- At the prime missed by the complementary-divisor experiment, j=11
has remainder 1. A proper divisor of the cofactor already suffices. -/
theorem example_16267729 :
    4066932 = 11*369721+1 ∧ 43*369721+5 = 94631*168 ∧
    94631+16267729 = 4*5*43*19026 ∧ ShortPair 16267729 ∧ Sol 16267729 := by
  refine ⟨by decide,by decide,by decide,
    ⟨5,43,94631,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩,?_⟩
  exact solve (M:=4066932) (j:=11) (r:=1) (k:=369721) (g:=1)
    (a:=43) (u:=5) (e:=1) (t:=94631) (by decide) (by decide) (by decide)
    (by decide) (by decide) (Or.inl (by decide))

/-- Use the next larger multiple of j instead. For M+r=j*k the
unreduced pair is now (4*r-1,4*j+1). -/
theorem upper_factor (hM : M+r = j*k) (ha : a*g = 4*j+1) (hu : u*g+1 = 4*r) :
    a*(4*M+1)+u = 4*(j*(a*k-u)) := by
  have he : a*(4*M+1)+u + 4*j*u = 4*j*(a*k) := by
    linarith only [congrArg (u * ·) ha,congrArg (a * ·) hu,congrArg (a * ·) hM]
  rw [← mul_assoc,Nat.mul_sub,← he,Nat.add_sub_cancel]

theorem upper_solve {e t : ℕ} (hM : M+r = j*k) (ha : a*g = 4*j+1)
    (hu : u*g+1 = 4*r) (he : e ∣ j) (ht : t ∣ a*k-u)
    (hs : 4*u*a ∣ e*t+(4*M+1) ∨ 4*u*a ∣ e*t+1) : Sol (4*M+1) := by
  have hua : 0 < u := Nat.pos_of_mul_pos_right (show 0 < u*g by omega)
  have haa : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*g by omega)
  have hd : e*t ∣ a*(4*M+1)+u := by
    rw [upper_factor hM ha hu]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul he ht) _
  rcases hs with hs|hs
  · exact sol_of_sieve_divisor (by omega) hua haa (dvd_refl _) hd hs
  · exact sol_of_sieve_divisor (by omega) hua haa (one_dvd _) hd hs

end ESC.Remainder
