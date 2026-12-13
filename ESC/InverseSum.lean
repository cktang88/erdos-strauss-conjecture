module

public import ESC.NormDivisor

@[expose] public section

/-! Retain the same quotient u in the determinant condition. In particular
both diagonal entries lie within a factor 4du of the off-diagonal p. -/
namespace ESC.InverseSum

open ESC.Leaves ESC.Unitary

variable {p t d a v u s : ℕ}

/-- Sieve just the left factor for coprimality with u. -/
theorem primitive (he : p*t+1 = 4*d*a*v) (hu : a+v = t*u) :
    a.Coprime v ↔ a.Coprime u := by
  have hat : a.Coprime t :=
    (show (p*t+1).Coprime t by simp).of_dvd_left
      (he.symm ▸ dvd_mul_of_dvd_left (Nat.dvd_mul_left a (4*d)) v)
  rw [← Nat.coprime_self_add_right, hu, Nat.coprime_mul_iff_right, and_iff_right hat]

/-- The balanced determinant model holds for every primitive reciprocal
hit, without any size restrictions from a chosen inverse rectangle. -/
theorem balanced (hr : Root p t a d) (hav : a < v)
    (he : p*t+1 = 4*d*a*v) (hu : a+v = t*u) :
    0 < u ∧ 4*d*u < p ∧ ∃ s w : ℕ, s*w = p^2+4*d*u^2 ∧
    s+p = 4*d*u*a ∧ w+p = 4*d*u*v ∧ s < p ∧ p < w ∧
    p < 4*d*u*s ∧ w < 4*d*u*p := by
  have ha := hr.nonunit
  have hd := hr.lower
  have hp := hr.product
  have ht : 0 < t := by have := hr.residue; omega
  have hpos : 0 < p := by omega
  have hup := Nat.pos_of_mul_pos_left (show 0 < t*u by omega)
  have ht' : t ≤ 2*d*a := by
    have hh := Nat.mul_le_mul_left (4*d*a^2) (show 1 ≤ d by omega)
    by_contra! h
    nlinarith only [hh, hr.short, Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  have hv : v < p := by
    by_contra! h
    have h2 : 0 < d*a*p := by positivity
    linarith only [he,h2,Nat.mul_le_mul_left p ht', Nat.mul_le_mul_left (4*d*a) h]
  obtain ⟨s,_,hst⟩ := hr.other
  have hs : s+p = 4*d*u*a := by
    apply Nat.eq_of_mul_eq_mul_left ht
    linarith only [he,hst,congrArg (4*d*a * ·) hu]
  have hsp : s < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    have h1 := Nat.mul_le_mul_left (4*d*a) (show a+1 ≤ v by omega)
    linarith only [he,hst,h1,Nat.le_mul_of_pos_right d (show 0 < a by omega),hd]
  have hsmall : 4*d*u < p := by
    have := Nat.mul_le_mul_left (4*d*u) (show 2 ≤ a by omega)
    omega
  have hle : p ≤ 4*d*u*v := by
    have := Nat.mul_le_mul_left (4*d*u) hav.le
    omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hle
  have hn : s*w = p^2+4*d*u^2 := by
    have hx : 4*d*u*a*v = p*(a+v)+u := by
      linarith only [congrArg (· * u) he,congrArg (p * ·) hu]
    linarith only [congrArg (· * (4*d*u)) hx,congrArg (· * (4*d*u*v)) hs,
      congrArg (· * (p+s)) hw,congrArg (· * p) hs,congrArg (· * p) hw]
  have hw' : w < 4*d*u*p := by
    have := Nat.mul_le_mul_left (4*d*u) hv.le
    omega
  refine ⟨hup,hsmall,s,w,hn,hs,by omega,hsp,?_,?_,hw'⟩
  · by_contra! h
    linarith only [Nat.mul_le_mul hsp.le h,hn,show 0 < 4*d*u^2 by positivity]
  · apply Nat.lt_of_mul_lt_mul_left (a:=p)
    linarith only [Nat.mul_le_mul_left s hw'.le,hn,show 0 < 4*d*u^2 by positivity]

end ESC.InverseSum
