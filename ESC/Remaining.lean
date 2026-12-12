module

public import ESC.AttackTree
public import ESC.SieveDepth
public import ESC.Transfer

@[expose] public section

/-!
# The remaining Type I obligation if both short Type II tests fail

Here u,a,s are the linear-sieve coordinates. See research/Remaining.md
for the relation to the parameters in Elsholtz–Tao, Section 3.
-/

namespace ESC

open scoped NumberTheorySymbols

/-- A short linear witness in the first branch, with an extra factorization,
a character constraint on the common factor and a small coordinate. -/
def TightI (p : ℕ) : Prop :=
  ∃ u a s v d e : ℕ, 0 < u ∧ 0 < a ∧ 0 < s ∧ 0 < d ∧ s < p ∧
    s*v = a*p+u ∧ s+p = 4*u*a*d ∧ u*e = a+v ∧ s*e = 4*a^2*d+1 ∧
    J(d | p) = -1 ∧ (min (min s e) (min (u*d) (u*a)))^5 < p^3

/-- The two Type II searches, sharing one cutoff. -/
def QuickII (M : ℕ) : Prop :=
  ∃ i, 0 < i ∧ 3*i^2 ≤ M ∧ ∃ r, Transfer.DualAt M i r ∨ Transfer.FixedAt M i r

/-- The product bound in these coordinates has constant strictly below 1. -/
theorem small_coordinate {p s e u a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hs : s < p) (he : s*e = 4*a^2*d+1) (h : s+p = 4*u*a*d) :
    (min (min s e) (min (u*d) (u*a)))^5 < p^3 := by
  let m := min (min s e) (min (u*d) (u*a))
  have h₁ : m ≤ min s e := min_le_left ..
  have h₂ : m ≤ min (u*d) (u*a) := min_le_right ..
  have hse : m^2 ≤ s*e := by
    rw [sq]
    exact Nat.mul_le_mul (h₁.trans (min_le_left ..)) (h₁.trans (min_le_right ..))
  have h3 : 2*(u*a*d) < p := by linarith
  have h4 : s*e ≤ 8*a^2*d := by
    have := (show 0 < a^2*d by positivity)
    linarith only [he, this]
  calc
    m^5 = m^2 * m^2 * m := by ring
    _ ≤ 8*a^2*d * (u*d)^2 * (u*a) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hse.trans h4)
        (Nat.pow_le_pow_left (h₂.trans (min_le_left ..)) 2)) (h₂.trans (min_le_right ..))
    _ = (2*(u*a*d))^3 := by ring
    _ < p^3 := Nat.pow_lt_pow_left h3 (by decide)

/-- Multiplication by 4d−1 preserves the symbol and changes the modulus
from s to p modulo 4d. This avoids splitting even d into prime factors. -/
theorem sign_flip_modulus {p s d : ℕ} (ho : Odd p) (hs : Odd s) (hd : 0 < d)
    (h : 4*d ∣ s+p) : J(d | s) = J(d | p) := by
  let t := 4*d-1
  have ht : t+1 = 4*d := by unfold t; omega
  have hto : Odd t := Nat.odd_iff.mpr (by omega)
  have hmod : s*t ≡ p [MOD 4*d] := by
    apply Nat.ModEq.add_left_cancel' s
    have hh : 4*d ∣ s + s*t := ⟨s, by rw [← ht]; ring⟩
    exact (Nat.mod_eq_zero_of_dvd hh).trans (Nat.mod_eq_zero_of_dvd h).symm
  have hsym : J(d | s*t) = J(d | p) := by
    rw [jacobiSym.mod_right' d (hs.mul hto), show (s*t) % (4*d) = p % (4*d) from hmod,
      ← jacobiSym.mod_right' d ho]
  rw [jacobiSym.mul_right' _ (show s ≠ 0 by have := Nat.odd_iff.mp hs; omega) (show t ≠ 0 by omega),
    jacobi_of_neg_one (s := t) hd (by rw [ht]), mul_one] at hsym
  exact hsym

theorem typeI_sign {p s d a e : ℕ} (hm : p % 4 = 1) (hd : 0 < d)
    (h : 4*d ∣ s+p) (he : s*e = 4*a^2*d+1) : J(d | p) = -1 := by
  have h4 := dvd_trans (Nat.dvd_mul_right 4 d) h
  have hs : s % 4 = 3 := by omega
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have hj : J(4*(a:ℤ)^2*d | s) = J(-1 | s) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast (show s ∣ 4*a^2*d+1 from ⟨e,he.symm⟩)
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four ho,one_mul,
    jacobiSym.pow_left, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hs,
    sign_flip_modulus (Nat.odd_iff.mpr (by omega : p%2 = 1)) ho hd h] at hj
  rcases jacobiSym.trichotomy a s with ha|ha|ha <;> rw [ha] at hj <;> norm_num at hj <;> exact hj

theorem tighten_typeI {p u a s v d : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (hu : 0 < u) (ha : 0 < a) (hs : 0 < s) (hs' : s < p) (hb : 2*u*a < p)
    (hv : a*p+u = s*v) (hd : s+p = 4*u*a*d) : TightI p := by
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
  have hup : u < p := by have := Nat.le_mul_of_pos_right (2*u) ha; omega
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu hup)).symm
  have hdiv : u ∣ p*(a+v) := by
    apply (Nat.dvd_add_left (dvd_refl u)).mp
    exact ⟨4*a*d*v,by linarith only [hv,congrArg (· * v) hd]⟩
  obtain ⟨e,he⟩ := cop.dvd_of_dvd_mul_left hdiv
  have he' : s*e = 4*a^2*d+1 := by
    apply Nat.eq_of_mul_eq_mul_left hu
    linarith only [congrArg (s * ·) he,congrArg (· * a) hd,hv]
  have h4 : 4*d ∣ s+p := ⟨u*a,by rw [hd]; ring⟩
  exact ⟨u,a,s,v,d,e,hu,ha,hs,hd',hs',hv.symm,hd,he.symm,he',
    typeI_sign hm hd' h4 he',small_coordinate ha hd' hs' he' hd⟩

private theorem quick_of_linear {M u a s v d : ℕ} (hp : (4*M+1).Prime)
    (hm : M % 3 = 0) (hu : 0 < u) (ha : 0 < a)
    (hv : a*(4*M+1)+u = s*v) (hd : s+1 = 4*u*a*d) : QuickII M := by
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
  have hit : Transfer.DualAt M (u*a*d) (u^2*d) := by
    refine ⟨⟨a^2*d, by ring⟩, ?_⟩
    rw [show 4*(u*a*d)-1 = s by rw [show 4*(u*a*d) = s+1 by rw [hd]; ring]; omega]
    apply (Nat.dvd_add_left (Nat.dvd_mul_right s (4*M+1))).mp
    exact ⟨4*u*d*v, by
      linarith only [congrArg (· * (4*u*d)) hv,congrArg (· * (4*M+1)) hd]⟩
  obtain ⟨j,hj,hb,hf,_⟩ := Transfer.dual_to_fixed (by positivity) hit
  exact (Transfer.residual_shortII_iff hp hm).mp
    ((Transfer.fixed_iff_shortII hp).mp ⟨j,_,hj,hb,hf⟩)

theorem quick_or_tight {M : ℕ} (hp : (4*M+1).Prime) (hm : M % 3 = 0) :
    Sol (4*M+1) ↔ QuickII M ∨ TightI (4*M+1) := by
  constructor
  · intro h
    obtain ⟨u,a,s,hu,ha,hs,hs',hb,⟨v,hv⟩,hd⟩ :=
      (sol_iff_shortSieve hp (by omega)).mp h
    rcases hd with ⟨d,hd⟩ | ⟨d,hd⟩
    · exact Or.inl (quick_of_linear hp hm hu ha hv hd)
    · exact Or.inr (tighten_typeI hp (by omega) hu ha hs hs' hb hv hd)
  · rintro (h | ⟨u,a,s,v,d,_,hu,ha,_,_,_,hv,hd,_⟩)
    · exact (Transfer.sol_iff_hybrid hp).mpr (.inl ((Transfer.residual_shortII_iff hp hm).mpr h))
    · exact sol_of_sieve hp.pos ⟨u,a,s,hu,ha,⟨v,hv.symm⟩,.inr ⟨d,hd⟩⟩

/-- One explicit open implication. A blanket assumption that the short tests
always succeed would be stronger than what this reduction asks for. -/
def Remaining : Prop :=
  ∀ p : ℕ, p.Prime → ThirdResidual p → ¬ QuickII (p/4) → TightI p

theorem conjecture_iff_remaining : Conjecture ↔ Remaining := by
  rw [conjecture_iff_residual]
  have iffAt (p : ℕ) (hp : p.Prime) (hr : ThirdResidual p) :
      Sol p ↔ QuickII (p/4) ∨ TightI p := by
    have h := hr.1.1
    simp [Mordell] at h
    have he : 4*(p/4)+1 = p := by omega
    have h3 : p/4 % 3 = 0 := by omega
    have H := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) h3
    rwa [he] at H
  constructor
  · exact fun h p hp hr hn => ((iffAt p hp hr).mp (h p hp hr)).resolve_left hn
  · intro h p hp hr
    apply (iffAt p hp hr).mpr
    by_cases hq : QuickII (p/4)
    · exact Or.inl hq
    · exact Or.inr (h p hp hr hq)

end ESC
