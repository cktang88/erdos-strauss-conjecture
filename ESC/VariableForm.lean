module

public import ESC.NormDivisor
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section

/-! Produce a new negative prime from two sum-of-squares representations. -/

namespace ESC.VariableForm
open scoped NumberTheorySymbols

variable {p q x y a b r d : ℕ}

/-- If the scaled input is square modulo a negative odd divisor,
the scaling coefficient has negative Jacobi symbol there. -/
theorem transfer (hp : p%4 = 1) (ho : Odd d) (hn : J(d | p) = -1)
    (hc : q.Coprime d) (he : p*q ≡ x^2 [MOD d]) : J(q | d) = -1 := by
  have hj : J((p*q : ℕ) | d) = J((x^2 : ℕ) | d) := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show (p*q)%d = (x^2)%d from he)
  rw [Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,
    jacobiSym.quadratic_reciprocity_one_mod_four hp ho,hn] at hj
  rcases jacobiSym.eq_one_or_neg_one (show (q:ℤ).gcd d = 1 by
    rw [Int.gcd_natCast_natCast];exact hc) with h|h
  · rw [h] at hj
    linarith only [hj,sq_nonneg (J(x | d))]
  · exact h

/-- A square multiplier cannot contribute a negative divisor through
either coordinate, regardless of the size of the representation. -/
theorem block (hp : p%4=1) (ho : Odd d) (hc : a.Coprime d)
    (he : p*a^2=x^2+y^2) (hd : d ∣ y) : J(d | p) ≠ -1 := by
  intro hn
  have h := transfer hp ho hn (hc.pow_left 2) (x:=x) (by
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).add_left _)
  rw [Nat.cast_pow,jacobiSym.pow_left] at h
  linarith only [h,sq_nonneg (J(a | d))]

private theorem coords (hp : p.Prime) (h4 : p%4=1) :
    ∃ x y : ℕ, p=x^2+y^2 ∧ 0 < y ∧ y ≤ x ∧ x < p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,he⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  have hpos (z w : ℕ) (e : z^2+w^2=p) : 0 < z := by
    by_contra! hz
    have he' : p=w*w := by rw [show z=0 by omega] at e;simpa [pow_two] using e.symm
    have := hp.eq_one_or_self_of_dvd w ⟨w,he'⟩
    rcases this with h|h <;> nlinarith [hp.two_le]
  have hu := hpos u v he
  have hv := hpos v u (by rw [add_comm,he])
  rcases le_total v u with h|h
  · exact ⟨u,v,he.symm,hv,h,by nlinarith⟩
  · exact ⟨v,u,by rw [add_comm,he],hu,h,by nlinarith⟩

/-- A linked prime is negative at both inputs and divides a mixed coordinate. -/
def Linked (p q r : ℕ) : Prop :=
  r.Prime ∧ 11 ≤ r ∧ r ≠ q ∧ J(r | p) = -1 ∧ J(r | q) = -1 ∧ r^2 ≤ p*q ∧
  ∃ x y a b : ℕ, p=x^2+y^2 ∧ q=a^2+b^2 ∧ 0 < b*y ∧ b*y < a*x ∧
    (r ∣ a*x+b*y ∨ r ∣ a*x-b*y) ∧ b^2*p ≡ q*x^2 [MOD r]

theorem linked (hp : p.Prime) (hm : Mordell p) (hq : q.Prime)
    (hq4 : q%4=1) (hl : q < p) (hj : J(q | p) = -1) : ∃ r, Linked p q r := by
  have hp4 : p%4=1 := by simp [Mordell] at hm;omega
  obtain ⟨x,y,hp',hy,hxy,hx⟩ := coords hp hp4
  obtain ⟨a,b,hq',hb,hab,ha⟩ := coords hq hq4
  let D := a*x-b*y
  let E := a*x+b*y
  have hd : D+b*y = a*x := Nat.sub_add_cancel (Nat.mul_le_mul hab hxy)
  have he : D*E+p*b^2=q*x^2 := by
    rw [hp',hq']
    unfold E
    nlinarith only [congrArg (· * (a*x+b*y)) hd]
  have hcop : (x:ℤ).gcd p=1 := by
    rw [Int.gcd_natCast_natCast]
    exact (Nat.coprime_of_lt_prime (by omega) hx hp).symm
  have hs : J((D*E : ℕ) | p) = -1 := by
    have h : J((D*E : ℕ) | p) = J((q*x^2 : ℕ) | p) := by
      apply jacobiSym.mod_left'
      rw [←he]
      exact_mod_cast (show D*E%p=(D*E+p*b^2)%p by simp)
    rw [h,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.sq_one' hcop,hj,mul_one]
  have hpos : 0 < D*E := by
    by_contra! h
    rw [show D*E=0 by omega,Nat.cast_zero,jacobiSym.zero_left hp.one_lt] at hs
    contradiction
  obtain ⟨r,hr,hrd,hrj⟩ := GlobalII.negative_prime hpos hs
  have hr11 : 11 ≤ r := by
    by_contra! h
    have := hm.small_symbol hr.pos h
    omega
  have hro := hr.odd_of_ne_two (by omega)
  have hc : p*b^2 ≡ q*x^2 [MOD r] := by
    rw [←he]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hrd).symm.add_right (p*b^2)
  have hne : r ≠ q := by
    rintro rfl
    have hh : r ∣ p*b^2 := Nat.modEq_zero_iff_dvd.mp (hc.trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right ..)))
    have hnp := (Nat.coprime_primes hr hp).mpr hl.ne
    exact Nat.not_dvd_of_pos_of_lt hb (by omega) (hr.dvd_of_dvd_pow (hnp.dvd_of_dvd_mul_left hh))
  have hprod : E^2+(a*y)^2+(b*x)^2 = p*q+2*(a*y)*(b*x) := by
    rw [hp',hq'];unfold E;ring
  have hbound : E^2 ≤ p*q := by nlinarith only [hprod,sq_nonneg (a*y-b*x : ℤ)]
  have hdiv := (hr.dvd_mul.mp hrd).symm
  have hrE : r ≤ E := by
    rcases hdiv with h|h
    · exact Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos) h
    · have := Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos) h
      unfold E;omega
  refine ⟨r,hr,hr11,hne,hrj,?_,(Nat.pow_le_pow_left hrE 2).trans hbound,
    x,y,a,b,hp',hq',by positivity,by have := Nat.pos_of_mul_pos_right hpos;omega,hdiv,by rw [mul_comm]; exact hc⟩
  rw [←jacobiSym.quadratic_reciprocity_one_mod_four hq4 hro]
  have hcq := (Nat.coprime_primes hq hr).mpr hne.symm
  rcases hdiv with h|h
  · let Z := (a*y-b*x)+(b*x-a*y)
    apply transfer hp4 hro hrj hcq (x:=Z)
    have hsq : p*q=E^2+Z^2 := by
      rcases le_total (a*y) (b*x) with h|h
      · have hz : Z+a*y=b*x := by unfold Z;omega
        nlinarith only [hprod,congrArg (· ^ 2) hz,congrArg (· * (a*y)) hz]
      · have hz : Z+b*x=a*y := by unfold Z;omega
        nlinarith only [hprod,congrArg (· ^ 2) hz,congrArg (· * (b*x)) hz]
    rw [hsq]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).add_right
      (Z^2)
  · apply transfer hp4 hro hrj hcq (x:=a*y+b*x)
    have hsq : p*q=D^2+(a*y+b*x)^2 := by
      rw [hp',hq']
      nlinarith only [congrArg (· ^ 2) hd,congrArg (· * (b*y)) hd]
    rw [hsq]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).add_right
      ((a*y+b*x)^2)


/-- A small starting prime supplies a different admissible multiplier. -/
theorem Linked.admissible (h : Linked p q r) (hl : 16*q < p) :
    11 ≤ r ∧ J(r | p) = -1 ∧ 4*r < p := by
  obtain ⟨_,hb,_,hj,_,hs,_⟩ := h
  exact ⟨hb,hj,by nlinarith only [hs,Nat.mul_lt_mul_of_pos_left hl (show 0 < p by omega)]⟩

/-- Even the whole Type II dual family cannot use a modulus dividing a
square-scaled coordinate and coprime to the scaling parameter. -/
theorem block_dual {i c : ℕ} (hp : p%4=1) (hc : a.Coprime d)
    (he : p*a^2=x^2+y^2) (hd : d ∣ y) (hi : 0 < i) (hb : 0 < c)
    (hl : 4*c*i ∣ d+1) : ¬ d ∣ p+4*c*i^2 := by
  intro h
  have ho : Odd d := by
    have : 4 ∣ d+1 := dvd_trans (show 4 ∣ 4*c*i from ⟨c*i,by ring⟩) hl
    exact Nat.odd_iff.mpr (by omega)
  exact block hp ho hc he hd (GlobalII.rescue_negative hp hb hi h hl).1

end ESC.VariableForm
