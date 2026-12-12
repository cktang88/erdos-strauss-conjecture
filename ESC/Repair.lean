module

public import ESC.Amplify
public import ESC.TwoShift
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# Two-term repairs of scaled Type II events

At source index i and input mp, keep t/x = 1/y with x = ty and
0 < t < m. The two other target terms are allowed to change freely.
-/

namespace ESC.Repair

open Amplify

variable {p i j l m t y c : ℕ}

/-- The balance and divisibility give the source triple by Event.realize. -/
def Source (p i y m t : ℕ) : Prop :=
  0 < t ∧ t < m ∧ ∃ r : ℕ, r ∣ i^2 ∧ (4*i-1)*(t*y) = m*p*i+r

theorem Source.realize (hi : 0 < i) (hp : 0 < p) (h : Source p i y m t) :
    ∃ k : ℕ, 0 < k ∧ Eqn (m*p) (t*y) (m*p*i) (m*p*k) := by
  obtain ⟨ht,hm,r,hr,he⟩ := h
  have ev : Event (m*p) i r := by
    refine ⟨hr,?_⟩
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (4*i-1) (m*p))).mpr
    exact ⟨4*t*y, by
      linarith only [he,congrArg (· * (m*p)) (show 4*i-1+1 = 4*i by omega)]⟩
  obtain ⟨x,k,_,hk,hx,_,eq⟩ := ev.realize (Nat.mul_pos (by omega) hp) hi
  have : x = t*y := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*i-1) (hx.trans he.symm)
  exact ⟨k,hk,this ▸ eq⟩

theorem Source.bound (hi : 0 < i) (h : Source p i y m t) :
    p*i < (4*i-1)*y := by
  obtain ⟨ht,hm,r,hr,he⟩ := h
  have hrp := Nat.pos_of_dvd_of_pos hr (show 0 < i^2 by positivity)
  exact Nat.lt_of_mul_lt_mul_left (a := t) (by
    linarith only [hrp,he,Nat.mul_le_mul_right (p*i) hm.le])

/-- A possible retained denominator can always be supplied at arbitrarily
large multipliers. The special choice r=i already suffices. -/
theorem sources_iff (hi : 0 < i) (hp : 0 < p) (hc : p.Coprime ((4*i-1)*y)) :
    (∀ H : ℕ, ∃ m t, H < m ∧ Source p i y m t) ↔ p*i < (4*i-1)*y := by
  constructor
  · intro h
    obtain ⟨m,t,_,hs⟩ := h 0
    exact hs.bound hi
  · intro hb H
    let A := (4*i-1)*y
    obtain ⟨w,hp',ha⟩ := Nat.chineseRemainder hc 1 0
    obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp ha
    let d := u+p*(H+2)
    have hd : H+2 ≤ d := by
      have := Nat.le_mul_of_pos_left (H+2) hp
      unfold d; omega
    have hmod : 1 ≡ A*d [MOD p] := by
      have hh : p*(A*(H+2)) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _)
      rw [show A*d = w+p*(A*(H+2)) by unfold d; rw [hu]; unfold A; ring]
      simpa using (hp'.add hh).symm
    have hA : p*i < A := hb
    have hpos : 1 ≤ A*d := Nat.mul_pos (by omega) (by omega)
    obtain ⟨m,hm⟩ := (Nat.modEq_iff_exists_eq_add hpos).mp hmod
    have ht : i*d < m := Nat.lt_of_mul_lt_mul_left (a := p) (by
      linarith only [hm,Nat.mul_le_mul_right d hA,hd,Nat.zero_le H])
    have hH := Nat.le_mul_of_pos_left d hi
    refine ⟨m,i*d,by omega,by omega,ht,i,dvd_pow_self _ (by decide),?_⟩
    unfold A at hm
    linarith only [congrArg (· * i) hm]

/-- A successful repair produces this target triple, with two multiples. -/
def Double (p i : ℕ) : Prop :=
  ∃ y j l m t : ℕ, 0 < j ∧ j ≤ l ∧ Source p i y m t ∧ Eqn p y (p*j) (p*l)

private theorem shrink (hp : 0 < p) (he : Eqn p y (p*j) (p*l)) :
    4*y*j*l = p*j*l + y*(j+l) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by positivity)
  unfold Eqn at he
  linarith only [he]

theorem indices (hi : 0 < i) (hp : 0 < p) (hj : 0 < j) (hjl : j ≤ l)
    (hs : Source p i y m t) (he : Eqn p y (p*j) (p*l)) :
    j*l < i*(j+l) ∧ j < 2*i := by
  have hb := hs.bound hi
  have hl : 0 < l := by omega
  have hy : 0 < y := Nat.pos_of_mul_pos_left (show 0 < (4*i-1)*y by omega)
  have h : j*l < i*(j+l) := Nat.lt_of_mul_lt_mul_left (a := y) (by
    linarith only [Nat.mul_lt_mul_of_pos_right hb (Nat.mul_pos hj hl),
      congrArg (· * i) (shrink hp he),
      congrArg (· * (y*j*l)) (show 4*i-1+1 = 4*i by omega)])
  exact ⟨h,Nat.lt_of_mul_lt_mul_right (a := l) (by
    linarith only [h,Nat.mul_le_mul_left i hjl])⟩


private theorem paired_target (hp : p.Prime) (hj : 0 < j) (hjl : j ≤ l)
    (hy : 0 < y) (he : Eqn p y (p*j) (p*l)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ j^2 ∧ p*w+j+l = 4*j*l := by
  have h := shrink hp.pos he
  have hl : 0 < l := by omega
  have hsmall : y < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := j*l)
    have h1 := Nat.le_mul_of_pos_right j hl
    have h2 := Nat.le_mul_of_pos_left l hj
    have h3 : 0 < y*(j*l) := by positivity
    linarith only [h,h3,Nat.mul_le_mul_left y h1,Nat.mul_le_mul_left y h2]
  have hdiv : y ∣ j*l := by
    apply (Nat.coprime_of_lt_prime hy.ne' hsmall hp).symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right y (j+l))).mpr
    rw [← mul_assoc,← h]
    exact ⟨4*j*l,by ring⟩
  obtain ⟨w,hw⟩ := hdiv
  have hw0 := Nat.pos_of_mul_pos_left (show 0 < y*w by rw [← hw]; positivity)
  have hb : p*w+j+l = 4*j*l := by
    apply Nat.eq_of_mul_eq_mul_left hy
    linarith only [h,congrArg (· * p) hw]
  have hprod : w ∣ j*l := ⟨y,hw.trans (mul_comm ..)⟩
  have hsum : w ∣ j+l := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left w p)).mpr
    rw [← add_assoc,hb,mul_assoc]
    exact dvd_mul_of_dvd_right hprod _
  refine ⟨w,hw0,?_,hb⟩
  apply (Nat.dvd_add_iff_left hprod).mpr
  rw [sq,← mul_add]
  exact dvd_mul_of_dvd_right hsum _

private theorem cutoff {w : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i < j)
    (hm : j < 2*i) (hs : j*l < i*(j+l)) (hb : p*w+j+l = 4*j*l) :
    p*w < (4*i-1)*(i+1)^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hij.le
  have hd1 : 1 ≤ d := by omega
  have hq : 4*i-1+1 = 4*i := by omega
  have hbound : j^2 ≤ (i+1)^2*d := by
    rw [hd]
    have hd' : d ≤ i^2 := by have := Nat.le_mul_of_pos_right i hi; rw [sq]; omega
    nlinarith only [hd1,hd']
  have hlt : p*w*d < (4*i-1)*j^2 := by
    have hh : l*d < i*j := by rw [hd] at hs ⊢; linarith
    have hq' : 4*j-1+1 = 4*j := by omega
    linarith only [Nat.mul_lt_mul_of_pos_left hh (show 0 < 4*j-1 by omega),
      congrArg (· * d) hb,congrArg (· * (l*d)) hq',congrArg (· * (i*j)) hq',
      congrArg (· * j^2) hq,congrArg (· * j) hd]
  exact Nat.lt_of_mul_lt_mul_right (a := d) (by
    linarith only [hlt,Nat.mul_le_mul_left (4*i-1) hbound])

/-- Each repair either hits the original dual row within the source bound
or the factor row within a cubic product bound. -/
theorem double_bound {M : ℕ} (hp : (4*M+1).Prime) (hi : 0 < i)
    (h : Double (4*M+1) i) :
    (∃ j c, 0 < j ∧ j ≤ i ∧ Transfer.DualAt M j c) ∨
    ∃ w j, 0 < w ∧ i < j ∧ j < 2*i ∧ (4*M+1)*w < (4*i-1)*(i+1)^2 ∧
      TwoShift.FactorAt M w j := by
  obtain ⟨y,j,l,m,t,hj,hjl,hs,he⟩ := h
  obtain ⟨ht,hb⟩ := indices hi hp.pos hj hjl hs he
  have hy := Nat.pos_of_mul_pos_left (show 0 < (4*i-1)*y from
    lt_trans (Nat.mul_pos hp.pos hi) (hs.bound hi))
  obtain ⟨w,hw,hd,hrel⟩ := paired_target hp hj hjl hy he
  have hf : TwoShift.FactorAt M w j := by
    have hl : 0 < l := by omega
    refine ⟨hd,4*l-1,?_⟩
    linarith only [hrel,congrArg (· * (4*l-1)) (show 4*j-1+1 = 4*j by omega),
      congrArg (· * j) (show 4*l-1+1 = 4*l by omega),show 4*l-1+1 = 4*l by omega]
  rcases le_or_gt j i with hji|hij
  · obtain ⟨c,hc⟩ := hd
    exact .inl ⟨j,c,hj,hji,(TwoShift.factor_iff_dual hj (hc.trans (mul_comm ..))).mp hf⟩
  exact .inr ⟨w,j,hw,hij,hb,cutoff hi hj hij hb ht hrel,hf⟩

/-- Every dual success through i admits the desired two-term replacement. -/
theorem double_of_dual {M : ℕ} (hp : (4*M+1).Prime) (hsmall : 4*i-1 < 4*M+1)
    (hj : 0 < j) (hb : j ≤ i) (h : Transfer.DualAt M j c) :
    Double (4*M+1) i := by
  obtain ⟨h',cert⟩ := (Transfer.dual_iff_cert hj).mp h
  obtain ⟨k,hk,_,eq⟩ := cert.complete
  have hi : 0 < i := by omega
  have hh := cert.offset
  have hlim := cert.offset_le
  have hc : (4*M+1).Coprime ((4*i-1)*(M+h')) :=
    (Nat.coprime_of_lt_prime (by omega) hsmall hp).mul_right
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp)
  have hb' : (4*M+1)*i < (4*i-1)*(M+h') := by
    have he : 4*i-1+1 = 4*i := by omega
    linarith only [cert.balance,cert.excess,congrArg (· * (M+h')) he,
      Nat.mul_le_mul_right (4*h'-1) hb,
      congrArg (· * j) (show 4*h'-1+1 = 4*h' by omega),
      congrArg (· * i) (show 4*h'-1+1 = 4*h' by omega)]
  obtain ⟨m,t,_,hs⟩ := (sources_iff hi hp.pos hc).mpr hb' 0
  rcases le_total j k with hl|hl
  · exact ⟨_,j,k,m,t,hj,hl,hs,eq⟩
  · refine ⟨_,k,j,m,t,hk,hl,hs,?_⟩
    unfold Eqn at *
    linarith only [eq]

/-- At small source indices the proposed repairs and ordinary dual hits
are exactly equivalent, even with no restrictions on the multiplier. -/
theorem double_iff_dual {M : ℕ} (hp : (4*M+1).Prime) (hi : 0 < i)
    (hsize : (4*i-1)*(i+1)^2 ≤ 4*M+1) :
    Double (4*M+1) i ↔ ∃ j c, 0 < j ∧ j ≤ i ∧ Transfer.DualAt M j c := by
  constructor
  · intro h
    rcases double_bound hp hi h with hit|⟨w,j,hw,_,_,hb,_⟩
    · exact hit
    exact False.elim ((not_lt_of_ge
      (hsize.trans (Nat.le_mul_of_pos_right (4*M+1) hw))) hb)
  · rintro ⟨j,c,hj,hb,h⟩
    have ht := Nat.mul_lt_mul_of_pos_left (show 1 < (i+1)^2 by nlinarith) (show 0 < 4*i-1 by omega)
    rw [mul_one] at ht
    exact double_of_dual hp (ht.trans_le hsize) hj hb h

/-- At square-root scale, checking the two indicated rows through i suffices. -/
theorem double_two_rows {M : ℕ} (hp : (4*M+1).Prime) (hi : 0 < i)
    (hsize : (4*i-1)*(i+1) ≤ 4*M+1) (h : Double (4*M+1) i) :
    (∃ j c, 0 < j ∧ j ≤ i ∧ Transfer.DualAt M j c) ∨
    ∃ w j, 0 < w ∧ w ≤ i ∧ i < j ∧ j < 2*i ∧ TwoShift.FactorAt M w j := by
  rcases double_bound hp hi h with hit|⟨w,j,hw,hij,hj,hb,hf⟩
  · exact .inl hit
  refine .inr ⟨w,j,hw,?_,hij,hj,hf⟩
  by_contra! hlt
  exact (not_lt_of_ge (show (4*i-1)*(i+1)^2 ≤ (4*M+1)*w by
    rw [sq,← mul_assoc]; exact Nat.mul_le_mul hsize hlt)) hb

/-- The second alternative is needed. The source bound 7 misses the first
dual hit at 8, but w=1 detects the repaired triple. -/
theorem example_1201 :
    Double 1201 7 ∧ TwoShift.FactorAt 300 1 8 ∧
    ¬ ∃ j c, 0 < j ∧ j ≤ 7 ∧ Transfer.DualAt 300 j c := by
  refine ⟨⟨312,8,39,1487,1484,by decide,by decide,
    ⟨by decide,by decide,7,by decide,by decide⟩,by unfold Eqn; decide⟩,
    by unfold TwoShift.FactorAt; decide,?_⟩
  rintro ⟨j,c,hj,hb,h⟩
  have hc := Nat.le_of_dvd (show 0 < j^2 by positivity) h.1
  have hj2 := Nat.pow_le_pow_left hb 2
  have check : ∀ a : Fin 8, ∀ b : Fin 50, 0 < a.val → ¬ Transfer.DualAt 300 a.val b.val := by
    unfold Transfer.DualAt
    decide +kernel
  exact check ⟨j,by omega⟩ ⟨c,by omega⟩ hj h

/-! When only one of the new denominators is a multiple of p, the
sum of the other two supplies a different parameter. -/

/-- The sum and discriminant attached to an ordered Type I pair. -/
theorem sum_parameters {x z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z) (hnd : ¬ p ∣ x*y)
    (he : Eqn p x y (p*z)) :
    ∃ e b v : ℕ, 0 < e ∧ 0 < b ∧ 0 < v ∧ 4*z = p*e+1 ∧
      x+y = p+v ∧ p+v = e*b ∧ (y-x)^2+b = (p+v)*v := by
  have hy : 0 < y := by omega
  have h : (4*z-1)*(x*y) = p*z*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    unfold Eqn at he
    linarith only [he,congrArg (· * (p*x*y)) (show 4*z-1+1 = 4*z by omega)]
  obtain ⟨e,he'⟩ := (hp.dvd_mul.mp (show p ∣ (4*z-1)*(x*y) by
    rw [h]; exact ⟨z*(x+y),by ring⟩)).resolve_right hnd
  have heq : 4*z = p*e+1 := by omega
  have hep := Nat.pos_of_mul_pos_left (show 0 < p*e by omega)
  have hmul : e*(x*y) = z*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc,← he',h,mul_assoc]
  have hcop : e.Coprime z := by
    have hh : (p*e).Coprime (4*z) := by rw [heq]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact (hh.of_dvd_left (Nat.dvd_mul_left _ _)).of_dvd_right (Nat.dvd_mul_left _ _)
  obtain ⟨b,hb⟩ := hcop.dvd_of_dvd_mul_left (show e ∣ z*(x+y) by rw [← hmul]; exact Nat.dvd_mul_right _ _)
  have hb0 := Nat.pos_of_mul_pos_left (show 0 < e*b by omega)
  have hc : x*y = z*b := by
    apply Nat.eq_of_mul_eq_mul_left hep
    rw [hmul,hb]; ring
  have hsq : (y-x)^2 + p*(x+y)+b = (x+y)^2 := by
    have hsq' : (y-x)^2+4*x*y = (x+y)^2 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hxy
      rw [hd,Nat.add_sub_cancel_left]; ring
    linarith only [hsq',hc,congrArg (· * b) heq,congrArg (· * p) hb]
  have hlt : p < x+y := Nat.lt_of_mul_lt_mul_right (a := x+y) (by rw [← sq]; omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hlt.le
  refine ⟨e,b,v,hep,hb0,by omega,heq,hv,hv.symm.trans hb,?_⟩
  rw [hv] at hsq
  linarith only [hsq]

/-- Conversely the square test produces an actual integral solution,
without having to assume parity or distinctness of the two roots. -/
theorem solve_sum {e b v D : ℕ} (hp : p%4 = 1) (he : e%4 = 3)
    (hb : 0 < b) (hs : p+v = e*b) (hsq : D^2+b = (p+v)*v) : Sol p := by
  have hdiv : 4 ∣ p*e+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,hp,he]
  obtain ⟨z,hz⟩ := hdiv
  have hz' : 0 < z := by omega
  have hsum : D^2+4*z*b = (p+v)^2 := by
    linarith only [hsq,congrArg (· * p) hs,congrArg (· * b) hz]
  have hsmall : D < p+v := by
    by_contra! hn
    linarith only [hsum,Nat.pow_le_pow_left hn 2,show 0 < 4*z*b by positivity]
  have parity (n : ℕ) : n^2%2 = n%2 := by
    rw [sq,Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h]
  have hpar : D%2 = (p+v)%2 := by
    rw [← parity D,← parity (p+v),← hsum,Nat.add_mod]
    have hh : 4*z*b%2 = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨2*z*b,by ring⟩
    rw [hh]; omega
  let x := (p+v-D)/2
  have ht : 2*x+D = p+v := by unfold x; omega
  have hx : 0 < x := by omega
  have hm : x*(x+D) = z*b := by
    linarith only [hsum,congrArg (· ^ 2) ht]
  refine ⟨x,x+D,p*z,hx,by omega,Nat.mul_pos (by omega) hz',?_⟩
  unfold Eqn
  have hh : 4*x*(x+D)*z = x*(x+D)+p*z*(2*x+D) := by
    rw [ht,hs,mul_assoc 4 x,hm]
    linarith only [congrArg (· * (z*b)) hz]
  linarith only [congrArg (· * p) hh]

end ESC.Repair
