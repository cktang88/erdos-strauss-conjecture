module

public import ESC.Encounter

@[expose] public section

/-! Large prime factors can exclude an entire reciprocal row, even if
one is free to change the two primes used in the witness. -/
namespace ESC.PrimeBound

open ESC.Leaves ESC.Unitary
variable {p t a d v K q m r j h : ℕ}

/-- An inequality for the leftover multiplier. For a=2,3 one needs
the offset lower bound in addition to 2ad<p. -/
theorem multiplier (ht : 19 ≤ t) (hr : Root p t a d)
    (he : p*t+1 = 4*d*a*v) : 7*d < p := by
  have hd := hr.lower
  have ha := hr.nonunit
  by_contra! h
  have hle : a ≤ 3 := by
    have hh := hr.product
    by_contra! h4
    have := Nat.mul_le_mul_right d (show 8 ≤ 2*a by omega)
    omega
  have hv := Nat.le_of_dvd (by omega : 0 < a+v) ((root_iff he).mp hr.congruence)
  have H := Nat.mul_le_mul_right t h
  have h19 := Nat.mul_le_mul_left d ht
  have hprod := Nat.mul_le_mul_left d hv
  interval_cases a <;> linarith only [hd,he,H,h19,hprod]

/-- One bound controls every prime factor of K, including the unspecified
primes of the cofactor. -/
def SmallFactors (p t : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → 4*r ∣ p*t+1 → 44*r^2 < p^2

theorem small (ht : 19 ≤ t) (hh : HitAt p t) : SmallFactors p t := by
  obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
  have h7 := multiplier ht hr he
  have hd : 44*d^2 < p^2 := by
    have hpow := Nat.pow_lt_pow_left h7 (by decide : 2 ≠ 0)
    nlinarith only [hpow]
  have hv0 := (Encounter.sizes hr hav he).2.2.2
  have hv : 44*v^2 < p^2 := by
    have hl := Nat.mul_le_mul_right (v^2) (Nat.mul_le_mul_left 4 hr.lower)
    exact lt_of_le_of_lt hl hv0
  intro r hpr hdiv
  rw [he, mul_assoc 4 d a, mul_assoc 4 (d*a) v] at hdiv
  have hr' := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdiv)
  have aux (z : ℕ) (h : r ≤ z) (hz : 44*z^2 < p^2) : 44*r^2 < p^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left h 2)) hz
  rcases hpr.dvd_mul.mp hr' with hda|hvr
  · rcases hpr.dvd_mul.mp hda with hrd|hra
    · exact aux d (Nat.le_of_dvd (by have := hr.lower;omega) hrd) hd
    · exact aux v ((Nat.le_of_dvd (by have := hr.nonunit;omega) hra).trans hav.le) hv
  · exact aux v (Nat.le_of_dvd (by omega) hvr) hv

/-- For every supplied prime, after dividing it out of m+pj, the
remaining cofactor must exceed sqrt(44) times the zero-based index. -/
theorem cofactor (eq : p*t+1 = 4*q*m)
    (hs : SmallFactors p (t+4*q*j)) (hr : r.Prime) (he : m+p*j = r*h) :
    44*j^2 < h^2 := by
  have hd : 4*r ∣ p*(t+4*q*j)+1 := ⟨q*h, by rw [SecondPrime.row eq,he]; ring⟩
  have hl := hs r hr hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  have hh : 0 < h := Nat.pos_of_mul_pos_left (show 0 < r*h by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=p^2)
  calc
    _ = 44*(p*j)^2 := by ring
    _ ≤ 44*(r*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 44*r^2*h^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hl (by positivity)

/-- Search only the surviving offsets. There is no hypothesis that
a solution can retain any prescribed prime. -/
def Need (i : ℕ) : Prop :=
  ∀ p, Core p → ¬ First p → p%5 = i → (i = 1 → ¬ SmallRoot.Pattern p) →
    ∃ t, 19 ≤ t ∧ t%4 = 3 ∧ 11*t^2 < p^2 ∧ SmallFactors p t ∧
      ∃ D : ℕ, D ∣ ((p*t+1)/4)^2 ∧ t^2 < 4*D ∧ D < (p*t+1)/4 ∧ t ∣ 4*D+1

theorem need_iff (i : ℕ) : Need i ↔ Encounter.Need i := by
  constructor
  · intro hn p hc hF h5 h11
    obtain ⟨t,ht,ht4,_,_,D,hd,_,_,hs⟩ := hn p hc hF h5 h11
    have hrow : p*t+1 = 4*((p*t+1)/4) := by
      have hmod : p%4 = 1 := by have hm := hc.mordell; simp [Mordell] at hm;omega
      have h4 : (p*t)%4 = 3 := by rw [Nat.mul_mod,hmod,ht4]
      omega
    have he : p*t+1 = 4*1*1*((p*t+1)/4) := by simpa using hrow
    exact ⟨t,ht,Encounter.of_hit hc ((iff_opposite hc hF).mpr (Encounter.of_divisor he hd hs))⟩
  · intro hn p hc hF h5 h11
    obtain ⟨t,ht,hf⟩ := hn p hc hF h5 h11
    have hh := (Encounter.exact hc hF).mpr hf
    have hf' := small ht hh
    obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
    refine ⟨t,ht,hr.residue,lt_of_le_of_lt (Nat.mul_le_mul_right _ hr.lower) hr.bound,hf',
      d*a^2,?_,by rw [← mul_assoc];exact (Encounter.sizes hr hav he).1,?_,
      by rw [← mul_assoc];exact hr.congruence⟩ <;>
      rw [he,mul_assoc 4 d a,mul_assoc 4 (d*a) v,Nat.mul_div_cancel_left _ (by decide)]
    · exact ⟨d*v^2,by ring⟩
    · rw [sq,←mul_assoc]
      have := hr.nonunit
      have := hr.lower
      exact Nat.mul_lt_mul_of_pos_left hav (by positivity)

theorem conjecture_iff : Conjecture ↔ Need 1 ∧ Need 4 := by
  rw [need_iff,need_iff,Encounter.conjecture_iff]

end ESC.PrimeBound
