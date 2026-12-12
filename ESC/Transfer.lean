module

public import ESC.CrossShift
public import ESC.TypeII

@[expose] public section

/-!
# Transferring a Type II divisor between the two searches

Write p = 4M+1. The sieve index h is the multiplier in a denominator p*h.
The first denominator is M+j. The indices need not agree.
-/

namespace ESC.Transfer
open CrossShift

variable {M h j r : ℕ}

/-- A hit of the Type II part of DualSweep, with the divisor specified. -/
def DualAt (M h r : ℕ) : Prop :=
  r ∣ h^2 ∧ (4*h-1) ∣ 4*M+1+4*r

/-- A hit of the Type II part of the test at x = M+j. -/
def FixedAt (M j r : ℕ) : Prop :=
  r ∣ (M+j)^2 ∧ (4*j-1) ∣ M+j+r

theorem dual_iff_cert (hh : 0 < h) :
    DualAt M h r ↔ ∃ j, Cert M j h r := by
  have hs : 4*h-1+1 = 4*h := by omega
  have hco : (4*h-1).Coprime 4 := by
    have h₄ : (4*h-1).Coprime (4*h) := by
      conv_rhs => rw [← hs]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact h₄.of_dvd_right (Nat.dvd_mul_right _ _)
  have hd : (4*h-1) ∣ 4*M+1+4*r ↔ (4*h-1) ∣ M+h+r := by
    rw [Nat.dvd_add_iff_right (dvd_refl (4*h-1)),
      show 4*h-1+(4*M+1+4*r) = 4*(M+h+r) by omega, hco.dvd_mul_left]
  constructor
  · rintro ⟨hr,hs'⟩
    obtain ⟨j,hj⟩ := hd.mp hs'
    have hj' := Nat.pos_of_mul_pos_left (show 0 < (4*h-1)*j by rw [← hj]; omega)
    refine ⟨j, hj', hh, Nat.pos_of_dvd_of_pos hr (by positivity), ?_, hr⟩
    linarith only [hj, congrArg (· * j) hs]
  · rintro ⟨j,c⟩
    refine ⟨c.divides, hd.mpr ⟨j,?_⟩⟩
    linarith only [c.balance, congrArg (· * j) hs]

private theorem of_cert (c : Cert M j h r) :
    FixedAt M j r ∧ M+j+r = (4*j-1)*h := by
  have hj := c.offset
  have he : M+j+r = (4*j-1)*h := by
    linarith only [c.balance, congrArg (· * h) (show 4*j-1+1 = 4*j by omega)]
  have hdiv : r ∣ (M+j)^2 := by
    apply (Nat.dvd_add_left (Nat.dvd_add c.dvd_product (Nat.dvd_mul_right r (M+j)))).mp
    rw [show (M+j)^2 + ((M+j)*h + r*(M+j)) = 4*j*((M+j)*h) by
      linarith only [congrArg (· * (M+j)) c.balance]]
    exact dvd_mul_of_dvd_right c.dvd_product _
  exact ⟨⟨hdiv,⟨h,he⟩⟩,he⟩

/-- The correct denominator x satisfies (4h−1)x = ph+r.
The same divisor r works at that denominator. No primality is needed. -/
theorem dual_to_fixed (hh : 0 < h) (hit : DualAt M h r) :
    ∃ j, 0 < j ∧ j ≤ M ∧ FixedAt M j r ∧ M+j+r = (4*j-1)*h ∧
      (4*h-1)*(M+j) = (4*M+1)*h+r ∧ Completes (4*M+1) (M+j) := by
  obtain ⟨j,c⟩ := (dual_iff_cert hh).mp hit
  obtain ⟨f,he⟩ := of_cert c
  obtain ⟨k,hk,_,eq⟩ := c.complete
  refine ⟨j,c.offset,c.offset_le,f,he,?_,_,_,by positivity,by positivity,eq⟩
  linarith only [c.balance, congrArg (· * (M+j)) (show 4*h-1+1 = 4*h by omega)]

private theorem coprime_shift (hp : (4*M+1).Prime) (hj : 0 < j) (hj' : j ≤ M) :
    (4*j-1).Coprime (M+j) := by
  have hco := Nat.coprime_of_lt_prime (by omega : M+j ≠ 0) (by omega) hp
  rw [show 4*j-1 = 4*(M+j) - (4*M+1) by omega]
  have h : (4*(M+j)-(4*M+1)).Coprime (4*(M+j)) :=
    (Nat.coprime_self_sub_left (by omega)).mpr
      ((Nat.coprime_of_lt_prime (by decide : 4 ≠ 0) (by omega) hp).mul_right hco)
  exact h.of_dvd_right (Nat.dvd_mul_left _ _)

/-- The multiplier that corresponds to a given prescribed-denominator hit. -/
theorem fixed_to_cert (hp : (4*M+1).Prime) (hj : 0 < j) (hj' : j ≤ M)
    (hit : FixedAt M j r) : ∃ h, Cert M j h r := by
  obtain ⟨hr, h, he⟩ := hit
  have hh := Nat.pos_of_mul_pos_left (show 0 < (4*j-1)*h by rw [← he]; omega)
  have hco := (coprime_shift hp hj hj').pow_right 2
  refine ⟨h,hj,hh,Nat.pos_of_dvd_of_pos hr (by positivity),?_,?_⟩
  · linarith only [he, congrArg (· * h) (show 4*j-1+1 = 4*j by omega)]
  · apply ((hco.of_dvd_right hr).symm.pow_right 2).dvd_of_dvd_mul_left
    rw [← mul_pow, ← he, add_sq]
    exact Nat.dvd_add (Nat.dvd_add hr (Nat.dvd_mul_left _ _)) (dvd_pow_self _ (by decide))

/-- No matching of the two indices is valid just from equality of their ranges. -/
theorem different_indices : DualAt 252 10 50 ∧ ¬ Completes 1009 262 ∧ Completes 1009 260 := by
  refine ⟨by unfold DualAt; decide,?_⟩
  have hp : Nat.Prime 1009 := by norm_num
  rw [← testFirst_iff hp (by decide) (by decide) (by decide) (by decide),
    ← testFirst_iff hp (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

/-- At least one of the two tests suffices at square-root index depth.
Only the smaller member of the fixed-denominator factor pair is needed. -/
def ShortII (M : ℕ) : Prop :=
  (∃ h r, 0 < h ∧ 3*h^2 ≤ M+2 ∧ DualAt M h r) ∨
  (∃ j r, 0 < j ∧ j ≤ M ∧ 4*j^2+j ≤ 2*M ∧ 3*j^2 ≤ M+2 ∧ r < M+j ∧ FixedAt M j r)

private theorem small_factor (hp : (4*M+1).Prime) (hj : 0 < j) (hj' : j ≤ M)
    (hit : FixedAt M j r) : ∃ t, t ≤ M+j ∧ FixedAt M j t := by
  rcases le_or_gt r (M+j) with hr | hr
  · exact ⟨r,hr,hit⟩
  obtain ⟨⟨t,ht⟩,hd⟩ := hit
  rw [pow_two] at ht
  have hle : t ≤ M+j := by
    by_contra! h
    have := Nat.mul_lt_mul_of_lt_of_lt hr h
    omega
  refine ⟨t,hle,⟨r,?_⟩,?_⟩
  · rw [pow_two,ht,mul_comm t r]
  · rw [add_comm]
    exact complementary_factor (coprime_shift hp hj hj') ht.symm (by rwa [add_comm])

private theorem sharp_fixed_bound (c : Cert M j h r) (hgt : j < h) (hr : r < M+j) :
    3*j^2 ≤ M+2 := by
  have hj := c.offset
  have hh := c.factor
  have hd := Nat.le_of_dvd (by positivity : 0 < h^2) c.divides
  by_cases ht : h+2 ≤ 3*j
  · have h₁ : (0 : ℤ) ≤ (h:ℤ)-j-1 := by omega
    have h₂ : (0 : ℤ) ≤ 3*(j:ℤ)-h-2 := by omega
    linarith only [c.balance, hd, mul_nonneg h₁ h₂]
  · have hm := Nat.mul_le_mul_left (4*j-1) (show 3*j ≤ h+1 by omega)
    have e : 4*j-1+1 = 4*j := by omega
    linarith only [c.balance, hr, hm, e, sq_nonneg (4*(j:ℤ)-3),
      congrArg (· * (3*j)) e, congrArg (· * (h+1)) e]

private theorem sharp_dual_bound (hp : (4*M+1).Prime) (c : Cert M j h r) (hle : h ≤ j) :
    3*h^2 ≤ M+2 := by
  have hh := c.factor
  have hd := Nat.le_of_dvd (by positivity : 0 < h^2) c.divides
  rcases hle.eq_or_lt with hje | hlt
  · subst j
    obtain ⟨w, hw⟩ := c.divides
    rcases le_or_gt 2 w with hw2 | hw2
    · have he := Nat.mul_le_mul_left r hw2
      rw [← hw] at he
      linarith only [c.balance, he, sq_nonneg ((h:ℤ)-2)]
    have hw' := Nat.pos_of_mul_pos_left (show 0 < r*w by rw [← hw]; positivity)
    rw [show w = 1 by omega, mul_one] at hw
    by_cases h1 : h = 1
    · rw [h1] at hw ⊢
      have he := c.balance
      rw [h1] at he
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h by omega)
    subst h
    have hprod : 4*M+1 = (2*k+3)*(6*k+11) := by linarith only [c.balance, hw]
    rw [hprod, Nat.prime_mul_iff] at hp
    omega
  · have hmul := Nat.mul_le_mul_left (4*h-1) (show h+1 ≤ j from hlt)
    have e : 4*h-1+1 = 4*h := by omega
    linarith only [c.balance, hd, hmul, hh, congrArg (· * (h+1)) e, congrArg (· * j) e]

/-- A complete two-way reduction for Type II. The short search does not
require a certificate and its transpose to hold simultaneously. -/
theorem fixed_iff_shortII (hp : (4*M+1).Prime) :
    (∃ j r, 0 < j ∧ j ≤ M ∧ FixedAt M j r) ↔ ShortII M := by
  constructor
  · rintro ⟨j,r,hj,hj',hit⟩
    obtain ⟨t,ht,hit⟩ := small_factor hp hj hj' hit
    obtain ⟨h,c⟩ := fixed_to_cert hp hj hj' hit
    have hh := c.factor
    rcases le_or_gt h j with hle | hle
    · exact .inl ⟨h,t,hh,sharp_dual_bound hp c hle,(dual_iff_cert hh).mpr ⟨j,c⟩⟩
    · have hlt : t < M+j := by
        by_contra! hge
        have hdiv := hit.2
        rw [le_antisymm ht hge, ← two_mul, mul_comm 2] at hdiv
        have := Nat.le_of_dvd (by decide : 0 < 2)
          ((coprime_shift hp hj hj').dvd_of_dvd_mul_left hdiv)
        omega
      refine .inr ⟨j,t,hj,hj',?_,sharp_fixed_bound c hle hlt,hlt,hit⟩
      have hmul := Nat.mul_le_mul_left (4*j-1) (show j+1 ≤ h from hle)
      have e : 4*j-1+1 = 4*j := by omega
      linarith only [c.balance, Nat.succ_le_of_lt hlt, hmul, congrArg (· * h) e,
        congrArg (· * (j+1)) e]
  · rintro (⟨h,r,hh,_,hit⟩ | ⟨j,r,hj,hj',_,_,_,hit⟩)
    · obtain ⟨j,hj,hj',hit,_⟩ := dual_to_fixed hh hit
      exact ⟨j,r,hj,hj',hit⟩
    · exact ⟨j,r,hj,hj',hit⟩

/-- The same restricted search also detects precisely the first branch of
DualSweep, including the bound on its original index. -/
theorem dual_iff_shortII (hp : (4*M+1).Prime) :
    (∃ h r, 0 < h ∧ h ≤ M ∧ DualAt M h r) ↔ ShortII M := by
  constructor
  · rintro ⟨h,r,hh,_,hit⟩
    obtain ⟨j,hj,hj',hit,_⟩ := dual_to_fixed hh hit
    exact (fixed_iff_shortII hp).mp ⟨j,r,hj,hj',hit⟩
  · intro hit
    obtain ⟨j,r,hj,hj',hit⟩ := (fixed_iff_shortII hp).mpr hit
    obtain ⟨t,ht,hit⟩ := small_factor hp hj hj' hit
    obtain ⟨h,c⟩ := fixed_to_cert hp hj hj' hit
    have hh := c.factor
    refine ⟨h,t,hh,?_,(dual_iff_cert hh).mpr ⟨j,c⟩⟩
    by_contra! hlt
    have hmul := Nat.mul_le_mul_left (4*j-1) (show M+1 ≤ h from hlt)
    have hprod := Nat.le_mul_of_pos_right M hj
    have e : 4*j-1+1 = 4*j := by omega
    linarith only [c.balance, ht, hmul, hprod, hj, Nat.zero_le M,
      congrArg (· * (M+1)) e, congrArg (· * h) e]

/-- For p ≡ 1 (mod 12), both searches can use the same upper limit
⌊√(M/3)⌋. This bounds the outer index only. -/
theorem residual_shortII_iff (hp : (4*M+1).Prime) (hm : M % 3 = 0) :
    ShortII M ↔ ∃ i, 0 < i ∧ 3*i^2 ≤ M ∧ ∃ r, DualAt M i r ∨ FixedAt M i r := by
  constructor
  · rintro (⟨h,r,hh,hb,hit⟩ | ⟨j,r,hj,_,_,hb,_,hit⟩)
    · exact ⟨h,hh,by omega,r,.inl hit⟩
    · exact ⟨j,hj,by omega,r,.inr hit⟩
  · rintro ⟨i,hi,hb,r,hit | hit⟩
    · exact .inl ⟨i,r,hi,by omega,hit⟩
    · have hii : i ≤ i^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hi
      exact (fixed_iff_shortII hp).mp ⟨i,r,hi,by omega,hit⟩

/-- This is a full single-input criterion. Type I retains its full range. -/
theorem sol_iff_hybrid (hp : (4*M+1).Prime) :
    Sol (4*M+1) ↔ ShortII M ∨
      ∃ j r : ℕ, 0 < j ∧ j ≤ M ∧ r ∣ (M+j)^2 ∧ (4*j-1) ∣ 4*r+1 := by
  have hm : 0 < M := by have := hp.two_le; omega
  rw [sol_iff_branch_short hp (by omega) (by omega), ← fixed_iff_shortII hp]
  constructor
  · rintro ⟨x,hx,h₂,r,hr,ht⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ x by omega)
    rw [show 4*(M+j)-(4*M+1) = 4*j-1 by omega] at ht
    rw [← pow_two] at hr
    rcases ht with h | h
    · exact .inl ⟨j,r,by omega,by omega,hr,by rwa [add_comm (M+j)]⟩
    · exact .inr ⟨j,r,by omega,by omega,hr,h⟩
  · rintro (⟨j,r,hj,hj',hr,h⟩ | ⟨j,r,hj,hj',hr,h⟩)
    · refine ⟨M+j,by omega,by omega,r,by rwa [← pow_two],.inl ?_⟩
      rwa [show 4*(M+j)-(4*M+1) = 4*j-1 by omega,add_comm r]
    · refine ⟨M+j,by omega,by omega,r,by rwa [← pow_two],.inr ?_⟩
      rwa [show 4*(M+j)-(4*M+1) = 4*j-1 by omega]

end ESC.Transfer
