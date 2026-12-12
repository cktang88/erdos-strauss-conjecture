module

public import ESC.PairBound

@[expose] public section

/-! Negative primes give two different residue classes of offsets. -/

namespace ESC.DistinctRows

open scoped NumberTheorySymbols

variable {p q t i j a b : ℕ}

/-- The offset is 4i+3, with i starting at zero. -/
def X (p i : ℕ) := p/4+1+i

def K (p i : ℕ) := (3*p+1)/4+p*i

theorem forms (ho : p%4 = 1) (i : ℕ) :
    4*X p i = p+(4*i+3) ∧ 4*K p i = p*(4*i+3)+1 := by
  unfold X K
  rw [show p*(4*i+3) = 4*(p*i)+3*p by ring]
  omega

/-- Dahan's common-factor obstruction, with the actual branch recorded.
The two divisibilities do not require coprimality of t and p. -/
theorem shared (hp : p.Prime) (hm : Mordell p) (hq : q.Prime) (hj : J(q | p) = -1)
    (hx : q ∣ p+t) (hk : q ∣ p*t+1) :
    q ∣ p+1 ∧ q%4 = 3 ∧ QuickII (p/4) := by
  have ho : p%4 = 1 := by simp [Mordell] at hm; omega
  have hq11 : 11 ≤ q := by
    by_contra! h
    have := hm.small_symbol hq.pos h
    omega
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four ho hodd] at hj
  have hpp := hp.one_lt
  have hprod : q ∣ (p-1)*(p+1) := by
    apply (Nat.dvd_add_left hk).mp
    rw [show (p-1)*(p+1)+(p*t+1) = p*(p+t) by
      linarith only [congrArg (· * (p+1)) (Nat.sub_add_cancel hpp.le)]]
    exact dvd_mul_of_dvd_right hx _
  have hplus := (hq.dvd_mul.mp hprod).resolve_left (by
    intro hminus
    have hmod := (Nat.modEq_iff_dvd' hpp.le).mpr hminus
    have h : J(p | q) = J(1 | q) := by
      apply jacobiSym.mod_left'
      exact_mod_cast (show p%q = 1%q from hmod.symm)
    rw [h,jacobiSym.one_left] at hj
    contradiction)
  have hneg : J(p | q) = J(-1 | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show (-1:ℤ)-p = -((p:ℤ)+1) by ring,dvd_neg]
    exact_mod_cast hplus
  have h3 : q%4 = 3 := by
    rw [hneg,jacobiSym.at_neg_one hodd] at hj
    exact (Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd)).resolve_left fun he => by
      rw [ZMod.χ₄_nat_one_mod_four he] at hj
      contradiction
  refine ⟨hplus,h3,?_⟩
  have he : 4*(p/4)+1 = p := by omega
  apply Linear.quick_of_divisor (u:=1) (a:=1) (y:=q) (by rwa [he])
    (by simp [Mordell] at hm; omega) (by decide) (by decide)
  · rwa [one_mul,he]
  · omega

theorem separate (hp : p.Prime) (hm : Mordell p) (hq : q.Prime) (hj : J(q | p) = -1)
    (hn : ¬ QuickII (p/4)) (hx : q ∣ X p i) (hk : q ∣ K p i) : False := by
  have ho : p%4 = 1 := by simp [Mordell] at hm;omega
  obtain ⟨ex,ek⟩ := forms ho i
  exact hn (shared hp hm hq hj (ex ▸ dvd_mul_of_dvd_right hx 4)
    (ek ▸ dvd_mul_of_dvd_right hk 4)).2.2

private theorem affine (hq : 0 < q) (hc : q.Coprime a) (b A : ℕ) :
    ∃ i, A ≤ i ∧ i < A+q ∧ ∀ k, q ∣ a*k+b ↔ k ≡ i [MOD q] := by
  have : NeZero q := ⟨hq.ne'⟩
  let x := -(a : ZMod q)⁻¹ * b - A
  have ht := ZMod.val_lt x
  have hd : q ∣ a*(A+x.val)+b := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_add,
      ZMod.natCast_zmod_val]
    unfold x
    rw [add_sub_cancel,← mul_assoc,mul_neg,ZMod.coe_mul_inv_eq_one _ hc.symm]
    ring
  refine ⟨A+x.val,by omega,by omega,fun k => ⟨fun hv => ?_,fun hv => ?_⟩⟩
  · apply Nat.ModEq.cancel_left_of_coprime hc
    exact Nat.ModEq.add_right_cancel' b ((Nat.modEq_zero_iff_dvd.mpr hv).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm)
  · exact (((hv.mul_left a).add_right b).dvd_iff (dvd_refl q)).mpr hd

/-- Every q-block contains two distinct positions, one for each row.
The final equivalences specify exactly the marked positions globally. -/
theorem two_positions (hp : p.Prime) (hm : Mordell p) (hq : q.Prime) (hj : J(q | p) = -1)
    (hn : ¬ QuickII (p/4)) (A : ℕ) :
    ∃ i j, A ≤ i ∧ i < A+q ∧ A ≤ j ∧ j < A+q ∧ i ≠ j ∧
      (∀ k, q ∣ X p k ↔ k ≡ i [MOD q]) ∧ (∀ k, q ∣ K p k ↔ k ≡ j [MOD q]) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : q.Coprime p := by
    rw [Nat.Coprime,← Int.gcd_natCast_natCast]
    by_contra h
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr h] at hj
    contradiction
  obtain ⟨i,hi,hi',hxi⟩ := affine hq.pos (Nat.coprime_one_right q) (p/4+1) A
  obtain ⟨j,hj1,hj2,hkj⟩ := affine hq.pos hc ((3*p+1)/4) A
  have hx (k : ℕ) : q ∣ X p k ↔ k ≡ i [MOD q] := by
    simpa only [X,one_mul,add_comm k] using hxi k
  have hk (k : ℕ) : q ∣ K p k ↔ k ≡ j [MOD q] := by
    simpa only [K,add_comm (p*k)] using hkj k
  refine ⟨i,j,hi,hi',hj1,hj2,?_,hx,hk⟩
  rintro rfl
  exact separate hp hm hq hj hn ((hx _).mpr .rfl) ((hk _).mpr .rfl)

/-- Each congruence in two_positions picks just one index in the block. -/
theorem unique_in_block {A : ℕ} (hi : A ≤ i) (hi' : i < A+q)
    (hj : A ≤ j) (hj' : j < A+q) (he : i ≡ j [MOD q]) : i = j := by
  have h : i-A ≡ j-A [MOD q] := by
    apply Nat.ModEq.add_right_cancel' A
    rwa [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
  have := h.eq_of_lt_of_lt (by omega) (by omega)
  omega

/-- In terms of the actual offsets, positions repeat modulo 4q. -/
theorem offset_iff : 4*i+3 ≡ 4*j+3 [MOD 4*q] ↔ i ≡ j [MOD q] := by
  exact ⟨fun h => Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' 3 h),fun h => (h.mul_left' 4).add_right 3⟩

/-- The offsets of the two marks are mutual inverses even modulo 4q. -/
theorem product (ho : p%4 = 1) (hx : q ∣ X p i) (hk : q ∣ K p j) :
    (4*i+3)*(4*j+3) ≡ 1 [MOD 4*q] := by
  have h₁ : 4*q ∣ p+(4*i+3) := by
    rw [← (forms ho i).1]
    exact Nat.mul_dvd_mul_left 4 hx
  have h₂ : 4*q ∣ p*(4*j+3)+1 := by
    rw [← (forms ho j).2]
    exact Nat.mul_dvd_mul_left 4 hk
  apply Nat.ModEq.add_left_cancel' (p*(4*j+3))
  rw [← add_mul]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₁ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr h₂).symm

/-- A restriction on possible separations. Zero character is possible. -/
theorem gap {h : ℕ} (ho : p%4 = 1) (hx : q ∣ X p i) (hk : q ∣ K p j)
    (hd : i+h=j ∨ j+h=i) : 0 ≤ J((4*h^2+1 : ℕ) | q) := by
  have he : (2*(i+j)+3)^2 = 4*h^2 + (4*i+3)*(4*j+3) := by
    rcases hd with rfl|rfl <;> ring
  have hz : (2*(i+j)+3)^2 ≡ 4*h^2+1 [MOD q] := by
    rw [he]
    exact ((product ho hx hk).of_dvd (Nat.dvd_mul_left q 4)).add_left _
  have hj : J((((2*(i+j)+3)^2:ℕ):ℤ) | q) = J((4*h^2+1 : ℕ) | q) := by
    apply jacobiSym.mod_left'
    unfold Nat.ModEq at hz
    exact_mod_cast hz
  rw [← hj,Nat.cast_pow,jacobiSym.pow_left]
  exact sq_nonneg _

theorem nonadjacent (ho : p%4 = 1) (hx : q ∣ X p i) (hk : q ∣ K p j)
    (hj : J(5 | q) = -1) : i+1 ≠ j ∧ j+1 ≠ i := by
  rw [← not_or]
  intro h
  have := gap ho hx hk h
  norm_num [hj] at this

/-- Zero in the gap bound occurs even for a negative prime on a
Mordell class. The example concerns spacing, without Type II failure. -/
theorem zero_example :
    13 ∣ X 1201 11 ∧ 13 ∣ K 1201 7 ∧ J(13 | 1201) = -1 ∧ J(65 | 13) = 0 := by
  refine ⟨by unfold X;decide,by unfold K;decide,?_,?_⟩ <;> norm_num

end ESC.DistinctRows
