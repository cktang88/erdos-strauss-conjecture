module

public import ESC.RemainderPair

@[expose] public section

/-! The component of the quotient divisibility lying in the gap can
already be read from the indices. -/
namespace ESC.AdelicPair

open RemainderPair
variable {p a b c n : ℕ}

theorem balance (hc : c+(p%a*b+p%b*a)=a*b) :
    (p/a+p/b+1)*(a*b) = p*(a+b)+c := by
  linear_combination expand p a b - hc

theorem unit (hc : c+(p%a*b+p%b*a)=a*b)
    (hab : a.Coprime b) (hp : p.Coprime (a*b)) : c.Coprime (a*b) := by
  have h : (a+b).Coprime (a*b) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨by simpa using hab.symm,by simpa using hab⟩
  have h' := hp.mul_left h
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  rw [← h'.gcd_eq_one]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right ..)
  apply (Nat.dvd_add_left (Nat.gcd_dvd_left c (a*b))).mp
  rw [← balance hc]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _

/-- Holds for every divisor, including proper prime powers. -/
theorem local_iff (hc : c+(p%a*b+p%b*a)=a*b)
    (hab : a.Coprime b) (hp : p.Coprime (a*b)) (hpc : p.Coprime c)
    (hn : n ∣ c) : n ∣ p/a+p/b+1 ↔ n ∣ a+b := by
  have hu := (unit hc hab hp).of_dvd_left hn
  rw [← hu.dvd_mul_right, balance hc, Nat.dvd_add_left hn,
    (hpc.symm.of_dvd_left hn).dvd_mul_left]

theorem common (hc : c+(p%a*b+p%b*a)=a*b)
    (hab : a.Coprime b) (hp : p.Coprime (a*b)) (hpc : p.Coprime c) :
    Nat.gcd c (p/a+p/b+1) = Nat.gcd c (a+b) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((local_iff hc hab hp hpc (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((local_iff hc hab hp hpc (Nat.gcd_dvd_left ..)).mpr (Nat.gcd_dvd_right ..))

theorem odd_iff (hc : c+(p%a*b+p%b*a)=a*b)
    (hab : a.Coprime b) (hp : p.Coprime (a*b)) (hpc : p.Coprime c)
    (ho : Odd c) : 4*c ∣ p/a+p/b+1 ↔ 4 ∣ p/a+p/b+1 ∧ c ∣ a+b := by
  rw [← local_iff hc hab hp hpc (dvd_refl c)]
  constructor
  · intro h
    exact ⟨dvd_trans (Nat.dvd_mul_right ..) h, dvd_trans (Nat.dvd_mul_left ..) h⟩
  · rintro ⟨h,k⟩
    exact ((Nat.coprime_two_left.mpr ho).pow_left 2).mul_dvd_of_dvd_of_dvd h k

end ESC.AdelicPair
