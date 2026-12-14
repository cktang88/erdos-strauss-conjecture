module

public import ESC.MixedFrame
public import ESC.PrimeSeed

@[expose] public section

/-! Allow an auxiliary primitive coordinate t in the norm. At (L,t) = (3,2)
negative prime seeds give the product identity before any divisor is selected. -/
namespace ESC.ScaledFrame

open scoped NumberTheorySymbols

variable {p s a b d L A t q W : ℕ}

def At (p L t : ℕ) : Prop :=
  ∃ s a b d A : ℕ, 0 < s ∧ p+s=4*A*a*d ∧ b^2+d*t^2=L*s ∧
    s.Coprime t ∧ (2*a*b)^2 ≡ t^2 [MOD s]

theorem root_iff (sum : b^2+d*t^2=L*s) (hc : s.Coprime t) :
    (2*a*b)^2 ≡ t^2 [MOD s] ↔ s ∣ 4*a^2*d+1 := by
  have h : s ∣ (2*a*b)^2 + 4*a^2*d*t^2 :=
    ⟨4*a^2*L,by linear_combination 4*a^2*sum⟩
  have he : t^2 + 4*a^2*d*t^2 = (4*a^2*d+1)*t^2 := by ring
  constructor
  · intro hr
    have hv := Nat.modEq_zero_iff_dvd.mp
      ((hr.symm.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr h))
    rw [he] at hv
    exact (hc.pow_right 2).dvd_of_dvd_mul_right hv
  · intro hd
    have hv := dvd_mul_of_dvd_left hd (t^2)
    rw [←he] at hv
    exact Nat.ModEq.add_right_cancel' (4*a^2*d*t^2)
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm)

theorem solve (hp : 0 < p) (hit : At p L t) : Sol p := by
  obtain ⟨s,a,b,d,A,_,row,sum,hc,root⟩ := hit
  have eq : p+s=4*(A*a*d) := by rw [row];ring
  have hx : 0 < A*a*d := by omega
  have h := dvd_mul_of_dvd_right ((root_iff sum hc).mp root) A
  rw [show A*(4*a^2*d+1)=A+p*a+s*a by linear_combination 0*row - a*row] at h
  have ht := (Nat.dvd_add_left (Nat.dvd_mul_right s a)).mp h
  exact ⟨_,_,_,hx,RatioTransfer.read hp hx eq (show p*(A*a*d)=A*(p*a)*d by ring) ht⟩

theorem fromProduct (hs : 0 < s) (hL : 0 < L) (det : p*L+b^2=q*d)
    (factor : q+t^2=4*A*a*L) (sum : b^2+d*t^2=L*s)
    (hc : s.Coprime t) (hr : (2*a*b)^2 ≡ t^2 [MOD s]) : At p L t := by
  refine ⟨s,a,b,d,A,hs,?_,sum,hc,hr⟩
  apply Nat.eq_of_mul_eq_mul_left hL
  linear_combination det + d*factor - sum

/-- A seed of determinant 3p has prime congruent to two modulo three. -/
theorem residue (hm : p%24=1) (h : PrimeSeed.Seed p 3 d) :
    d%2=1 ∧ d%3=2 := by
  obtain ⟨hd,hj,c,hr⟩ := h
  have h4 : p%4=1 := by omega
  have ho : Odd d := by
    apply Nat.odd_iff.mpr
    rcases hd.eq_two_or_odd with h2|h2
    · rw [h2,Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight] at hj
      split_ifs at hj; omega
    · exact h2
  refine ⟨Nat.odd_iff.mp ho,?_⟩
  have he := jacobiSym.quadratic_reciprocity_one_mod_four h4 ho
  rw [hj] at he
  by_contra h3
  rcases (show d%3=0 ∨ d%3=1 by omega) with h0|h1
  · have hd3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp
      (Nat.dvd_of_mod_eq_zero h0)
    rw [←hd3, ← jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq p 3)),
      show p%3=1 by omega] at he
    norm_num at he
  have hsq : J(-(p:ℤ)*(3:ℕ) | d) = J((c:ℤ)^2 | d) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [neg_mul,sub_neg_eq_add,add_comm]
    exact_mod_cast hr
  have hd3 : J(d | 3) = 1 := by
    rw [← jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq d 3)),h1]
    norm_num
  rw [neg_mul,jacobiSym.neg _ ho,jacobiSym.mul_left,he,jacobiSym.pow_left] at hsq
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h,
      ← jacobiSym.quadratic_reciprocity_one_mod_four h (by decide : Odd 3),hd3] at hsq
    nlinarith
  · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul,neg_one_mul,
      ← jacobiSym.quadratic_reciprocity_three_mod_four h (by decide : 3%4=3),hd3] at hsq
    nlinarith

/-- No divisibility condition remains except the selection of a factor of W.
The last two equalities give the integral row before choosing that factor. -/
def Row (p d b s W : ℕ) : Prop :=
  0 < s ∧ s.Coprime 2 ∧ 0 < W ∧ b^2+d*2^2=3*s ∧ p+s=4*W*d

theorem makeRow (hm : p%24=1) (hd : d%2=1) (h3 : d%3=2)
    (hb : b^2%12=1) (hr : d ∣ p*3+b^2) : ∃ s W, Row p d b s W := by
  obtain ⟨q,hq⟩ := hr
  have hmod : d*q%12=4 := by
    rw [←hq,Nat.add_mod,hb,Nat.mul_mod,show p%12=1 by omega]
  have h12 : q%12=8 := by
    rw [Nat.mul_mod] at hmod
    rcases (show d%12=5 ∨ d%12=11 by omega) with h|h <;> rw [h] at hmod <;> omega
  have hW : 12 ∣ q+4 := by omega
  have hs : 3 ∣ b^2+d*2^2 := by omega
  obtain ⟨W,hW⟩ := hW
  obtain ⟨s,hs⟩ := hs
  refine ⟨s,W,by omega, Nat.coprime_comm.mpr (Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (by omega))), by omega,hs,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  linear_combination hq + d*hW - hs

/-- Every input prime in the residual classes has a bounded prime d.
The same d works for an unbounded progression of b's. -/
theorem start (hp : p.Prime) (hm : p%24=1) :
    ∃ d b : ℕ, PrimeSeed.Seed p 3 d ∧ d^2 ≤ 4*p ∧
      ∀ k : ℕ, ∃ s W, Row p d (b+6*d*k) s W := by
  obtain ⟨d,h,hd⟩ := PrimeSeed.supply hp (by omega) (L:=3) (by decide)
    (by have := hp.two_le; omega)
  obtain ⟨ho,h3⟩ := residue hm h
  obtain ⟨c,hc⟩ := h.2.2
  have h6 : d.Coprime 6 := by rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,show d%6=5 by omega];decide
  obtain ⟨b,hb,hb6⟩ := Nat.chineseRemainder h6 c 1
  refine ⟨d,b,h,by omega,?_⟩
  intro k
  apply makeRow hm ho h3
  · have h6' : (b+6*d*k)%6=1 := by
      have h0 : 6 ∣ 6*d*k := dvd_mul_of_dvd_left (dvd_mul_right 6 d) k
      rw [Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp h0]
      change b%6=1%6 at hb6
      omega
    rw [Nat.pow_mod]
    rcases (show (b+6*d*k)%12=1 ∨ (b+6*d*k)%12=7 by omega) with he|he <;> rw [he]
  · have ht : b+6*d*k ≡ c [MOD d] := by
      simpa using hb.add (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_mul_left d 6) k))
    exact Nat.modEq_zero_iff_dvd.mp (((ht.pow 2).add_left _).trans (Nat.modEq_zero_iff_dvd.mpr hc))

theorem finish (h : Row p d b s W) (ha : a ∣ W) (hr : (a*b)^2 ≡ 1 [MOD s]) :
    At p 3 2 := by
  obtain ⟨hs,hc,_,sum,row⟩ := h
  obtain ⟨A,hA⟩ := ha
  refine ⟨s,a,b,d,A,hs,by rw [row,hA];ring,sum,hc,?_⟩
  simpa only [mul_assoc,mul_pow,mul_one] using hr.mul_left (2^2)

/-- At b=1 the remaining factor can always be taken to be 1. -/
theorem first (hm : p%24=1) (miss : ¬ At p 3 2) : Confined3 ((3*p+1)/4) := by
  intro d hd
  have h : (3*p+1)/4%6=1 := by omega
  have ho : d%2=1 := by
    by_contra hh
    have := (show 2 ∣ d by omega).trans hd
    omega
  by_contra hh
  have h3 : d%3=2 := by
    by_contra hh'
    have := (show 3 ∣ d by omega).trans hd
    omega
  have hdiv : d ∣ p*3+1^2 := hd.trans ⟨4,by omega⟩
  obtain ⟨s,W,row⟩ := makeRow hm ho h3 (by decide) hdiv
  exact miss (finish row (one_dvd W) (by simp [Nat.ModEq]))

theorem at_225289 : At 225289 3 2 :=
  ⟨143,31,5,101,18,by decide,by decide,by decide,by decide,by decide⟩

theorem at_2457529 : At 2457529 3 2 :=
  ⟨47,66,5,29,321,by decide,by decide,by decide,by decide,by decide⟩

theorem at_124138249 : At 124138249 3 2 :=
  ⟨207,16022,5,149,13,by decide,by decide,by decide,by decide,by decide⟩

end ESC.ScaledFrame
