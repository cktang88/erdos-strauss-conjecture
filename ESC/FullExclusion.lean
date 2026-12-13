module

public import ESC.GlobalII
public import ESC.ProjectiveTensor

@[expose] public section

/-! Projecting the dual tests before selecting any nonresidue factor. -/

namespace ESC.FullExclusion
open scoped NumberTheorySymbols

variable {M p d i z N a b u : ℕ}

/-- A factor in a dual form whose residue is specified only up to sign. -/
def Dual (p z : ℕ) : Prop :=
  ∃ d i : ℕ, 0 < d ∧ 0 < i ∧ z ∣ p+4*d*i^2 ∧
    (z ≡ 1 [MOD 4*d*i] ∨ 4*d*i ∣ z+1)

private theorem one (hd : 0 < d) (ho : Odd z) (he : z ≡ 1 [MOD 4*d]) :
    J(d | z) = 1 := by
  rw [jacobiSym.mod_right' d ho, show z % (4*d) = 1 % (4*d) from he,
      Nat.mod_eq_of_lt (by omega : 1 < 4*d)]
  simp

theorem positive (hp : (4*M+1).Prime) (hm : M%3 = 0) (hn : ¬QuickII M)
    (h : Dual (4*M+1) z) : J(z | 4*M+1) = 1 := by
  obtain ⟨d,i,hd,hi,hz,h|h⟩ := h
  · have hzd := h.of_dvd (Nat.dvd_mul_right (4*d) i)
    have hzi := h.of_dvd (show 4*i ∣ 4*d*i by rw [mul_right_comm]; exact Nat.dvd_mul_right ..)
    have h4 : z%4 = 1 := hzd.of_dvd (Nat.dvd_mul_right 4 d)
    have ho := Nat.odd_iff.mpr (by omega : z%2 = 1)
    let p := 4*M+1
    have e : J(p | z) = J(-(4*(d:ℤ)*i^2) | z) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show -(4*(d:ℤ)*i^2) - p = -((p:ℤ)+4*d*i^2) by ring,dvd_neg]
      exact_mod_cast hz
    change J(z | p) = 1
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by unfold p; omega : p%4 = 1) ho,
      e,jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four h4,jacobiSym.mul_left,
      jacobiSym.mul_left,jacobiSym.at_four ho,one hd ho hzd,jacobiSym.pow_left,one hi ho hzi]
    norm_num
  · exact (hn (GlobalII.rescue hp hm hd hi hz h).1).elim

/-- All divisors of p+4 are automatically available, not just the whole. -/
theorem first (hz : z ∣ p+4) (hp : p%4=1) : Dual p z := by
  have h : Odd z := Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (p+4)%2 = 1)) hz
  rw [Nat.odd_iff] at h
  refine ⟨1,1,by decide,by decide,by simpa using hz,?_⟩
  by_cases h4 : z%4=1
  · left;exact h4
  · right; norm_num; omega

/-- A dual factor can be cancelled from the product of two ordinary
projective labels at a different offset. -/
theorem bridge (hp : (4*M+1).Prime) (hm : M%3 = 0) (hn : ¬QuickII M)
    (h : Dual (4*M+1) z) (hc : ProjectiveTensor.Pair (4*M+1) a b)
    (he : a*b*z=N*u^2) (hj : J(N | 4*M+1) = -1) : Sol (4*M+1) := by
  by_contra hf
  have h1 := ProjectiveTensor.positive hp (by omega) hf hc
  have h2 := positive hp hm hn h
  have h3 : J(((a*b*z : ℕ) : ℤ) | 4*M+1) = 1 := by
    rw [Nat.cast_mul,jacobiSym.mul_left,h1,h2,mul_one]
  rw [he,Nat.cast_mul,Nat.cast_pow,pow_two,jacobiSym.mul_left,jacobiSym.mul_left,hj] at h3
  nlinarith [sq_nonneg J(u | 4*M+1)]


/-- The reciprocal row with minus one has no orientation test. Both signs
give an equality of characters, including at composite offsets. -/
theorem reflected {r K : ℕ} (hp : p%4=1) (hr : r%4=1) (h : p*r=4*K+1)
    (ha : a ∣ K) (hb : b ∣ K) (he : a ≡ b [MOD r] ∨ r ∣ a+b) :
    J(a | p) = J(b | p) := by
  have ho : Odd r := Nat.odd_iff.mpr (by omega)
  have ht (w : ℕ) (hw : w ∣ K) : J(w | p) = J(w | r) := by
    by_cases hz : w=0
    · subst w
      simp at hw
      have hpr : p*r=1 := by omega
      have hp1 : p=1 := by nlinarith [show 0 < p by omega, show 0 < r by omega]
      rw [hp1,one_mul] at hpr
      rw [hp1,hpr]
    have hc : p*r ≡ 1 [MOD 4*w] := by
      rw [h]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left 4 hw)).add_right 1
    have hj := one (Nat.pos_of_ne_zero hz) ((Nat.odd_iff.mpr (by omega : p%2=1)).mul ho) hc
    rw [jacobiSym.mul_right' _ (by omega : p ≠ 0) (by omega : r ≠ 0)] at hj
    rcases jacobiSym.trichotomy w p with e|e|e <;> rw [e] at hj ⊢ <;> omega
  rw [ht a ha,ht b hb]
  rcases he with e|e
  · exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr e)
  have hneg : J(a | r) = J(-(b:ℤ) | r) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(b:ℤ) - a = -((a:ℤ)+b) by ring,dvd_neg]
    exact_mod_cast e
  rw [hneg,jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four hr,one_mul]

/-- The separator at 8761 is incompatible with the reflected array. -/
theorem example8761 : Sol 8761 := by
  have he := reflected (p:=8761) (r:=105) (K:=229976) (a:=8) (b:=323)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp : Nat.Prime 8761 := by norm_num
  have h : ProjectiveTensor.Pair 8761 9 38 :=
    ⟨47,102942,⟨by decide,.inl (by decide)⟩,by decide,by decide,by decide⟩
  by_contra hh
  have ha := ProjectiveTensor.positive hp (by decide) hh h
  have hc : J(((8*323*(9*38) : ℕ) : ℤ) | 8761) = 1 := by
    rw [Nat.cast_mul,jacobiSym.mul_left,ha,Nat.cast_mul,jacobiSym.mul_left,←he]
    norm_num
  rw [show (8*323*(9*38):ℕ)=17*228^2 by decide,Nat.cast_mul,jacobiSym.mul_left] at hc
  norm_num at hc

end ESC.FullExclusion
