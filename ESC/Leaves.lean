module

public import ESC.Negative
public import ESC.Link
public import ESC.DistinctRows

@[expose] public section

/-! A shared root test for the two orders of the linked offsets.
The universal statements at the end are open propositions. -/

namespace ESC.Leaves

open scoped NumberTheorySymbols

variable {p t s a d : ℕ}

/-- Conditions necessary for an exception, all derived from the input. -/
structure Core (p : ℕ) : Prop where
  prime : p.Prime
  survives : FourthResidual p
  sparse : Sparse p
  noII : ¬ QuickII (p/4)
  noOne : ¬ One.UnitHit p

theorem Core.mordell (h : Core p) : Mordell p := h.survives.1.1.1

/-- The same coefficient, short offset and quadratic root for both rows. -/
structure Root (p t a d : ℕ) : Prop where
  lower : 11 ≤ d
  sign : J(d | p) = -1
  nonunit : 1 < a
  product : 2*a*d < p
  residue : t%4 = 3
  short : t^2 ≤ 4*d*a^2
  congruence : t ∣ 4*d*a^2+1

/-- The lower offset s is the shorter one. -/
def First (p : ℕ) : Prop :=
  ∃ t a d, Root p t a d ∧ 19 ≤ t ∧ 4*d*a ∣ p+t

/-- The complementary offset e is the shorter one. -/
def Second (p : ℕ) : Prop :=
  ∃ t a d, Root p t a d ∧ 4*d*a ∣ p*t+1

theorem Root.bound (h : Root p t a d) : d*t^2 < p^2 := by
  calc
    _ ≤ d*(4*d*a^2) := Nat.mul_le_mul_left _ h.short
    _ = (2*a*d)^2 := by ring
    _ < p^2 := Nat.pow_lt_pow_left h.product (by decide)

/-- From the shorter side recover the other offset, with no ambiguity. -/
theorem Root.other (h : Root p t a d) :
    ∃ e, t < e ∧ t*e = 4*d*a^2+1 := by
  obtain ⟨e,he⟩ := h.congruence
  refine ⟨e,?_,he.symm⟩
  by_contra! hle
  have := Nat.mul_le_mul_left t hle
  rw [← sq] at this
  have := h.short
  omega

private theorem solve (hp : 0 < p) (hd : 0 < d) (ha : 0 < a)
    (hx : 4*d*a ∣ p+s) (he : s*t = 4*d*a^2+1) : Sol p := by
  have hg : 0 < d*a := Nat.mul_pos hd ha
  have hs : 4*(d*a) ∣ s+p := by rwa [←mul_assoc,add_comm]
  have hv : s*t = 4*(d*a)*a+1 := by rw [he];ring
  obtain ⟨r,T,c,k,hf,hl⟩ := Inverse.reduce hg (Nat.dvd_mul_left a d) hs hv
  exact Inverse.solve hp hg hf (Nat.dvd_mul_left a d) hl

theorem First.sol (hp : 0 < p) (h : First p) : Sol p := by
  obtain ⟨t,a,d,hr,_,hx⟩ := h
  obtain ⟨e,_,he⟩ := hr.other
  exact solve (d:=d) (a:=a) hp (by have := hr.lower;omega) (by have := hr.nonunit;omega) hx he

theorem Second.sol (hp : 0 < p) (h : Second p) : Sol p := by
  obtain ⟨t,a,d,hr,hk⟩ := h
  obtain ⟨s,_,he⟩ := hr.other
  have edge : Link.Edge p s t (d*a) a :=
    ⟨by rwa [← mul_assoc],by rw [mul_comm s,he];ring⟩
  exact solve (s:=s) (t:=t) (d:=d) (a:=a) hp (by have := hr.lower;omega) (by have := hr.nonunit;omega)
    (by rw [mul_assoc]; exact edge.shared) (by rwa [mul_comm])

/-- A diagonal link would supply a Type II solution via a common negative
prime. It is excluded before sorting the two offsets. -/
theorem off_diagonal (h : Core p) (hd : 0 < d) (hn : J(d | p) = -1)
    (hx : d ∣ p+s) (hk : d ∣ p*t+1) : s ≠ t := by
  rintro rfl
  obtain ⟨q,hq,hqd,hj⟩ := GlobalII.negative_prime hd hn
  exact h.noII (DistinctRows.shared h.prime h.mordell hq hj (hqd.trans hx) (hqd.trans hk)).2.2

/-- Both affine divisibilities follow from a short coprime pair. -/
theorem linked (h : Core p) (hh : ShortPair p) :
    ∃ s t a d : ℕ, 19 ≤ s ∧ 1 < a ∧ 11 ≤ d ∧ J(d | p) = -1 ∧ 2*a*d < p ∧
      s%4 = 3 ∧ t%4 = 3 ∧ s*t = 4*d*a^2+1 ∧
      4*d*a ∣ p+s ∧ 4*d*a ∣ p*t+1 := by
  obtain ⟨u,a,s,hu,ha,_,_,_,hs,hsp,⟨v,hv⟩,⟨d,hd⟩⟩ := hh
  have hp := h.prime
  have hm := h.mordell
  have ho : p%4 = 1 := by simp [Mordell] at hm;omega
  have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
  have hx : 4*d*a ∣ p+s := ⟨u,by rw [add_comm,hd];ring⟩
  have h4 : 4 ∣ p+s := (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _).trans hx
  have hs3 : s%4 = 3 := by omega
  have han : 1 < a := by
    by_contra! hle
    have hr : One.Rows p (u+1) 0 0 := by
      refine .inl ⟨u,s,hu,?_,by omega,⟨v,?_⟩,d,?_⟩
      · have := Nat.le_mul_of_pos_right (4*u) ha
        have := Nat.le_mul_of_pos_right (4*u*a) hd'
        omega
      · rwa [show a = 1 by omega,one_mul] at hv
      · rwa [show a = 1 by omega,mul_one,add_comm s] at hd
    exact h.noOne (hr.hit hp ho)
  have hcop : s.Coprime u := by
    have hsp' := Nat.coprime_of_lt_prime (by omega : s ≠ 0) hsp hp
    exact (Nat.coprime_self_add_right.mpr hsp'.symm).of_dvd_right ⟨4*a*d,by rw [hd];ring⟩
  have ht : s ∣ 4*a^2*d+1 := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨a+v,by linarith only [hv,congrArg (· * a) hd]⟩
  obtain ⟨t,ht⟩ := ht
  have hs4 : 4*d ∣ s+p := ⟨u*a,by rw [hd];ring⟩
  have hn := typeI_sign ho hd' hs4 ht.symm
  have hl : 11 ≤ d := by
    by_contra! hlt
    have := hm.small_symbol hd' hlt
    omega
  have hb : 2*a*d < p := by
    have := Nat.le_mul_of_pos_right (4*a*d) hu
    linarith
  have ht3 : t%4 = 3 := by
    have ht4 : 4 ∣ s*t-1 := ⟨a^2*d,by rw [←ht]; ring_nf; omega⟩
    have hmod : (s*t)%4 = 1 := by omega
    rw [Nat.mul_mod,hs3] at hmod
    omega
  have he : s*t = 4*d*a^2+1 := by rw [← ht]; ring
  have hk : 4*d*a ∣ p*t+1 := by
    apply (Nat.dvd_add_left (show 4*d*a ∣ 4*d*a*a from Nat.dvd_mul_right _ _)).mp
    rw [show p*t+1+4*d*a*a = (p+s)*t by linarith only [he]]
    exact dvd_mul_of_dvd_left hx _
  exact ⟨s,t,a,d,hs,han,hl,hn,hb,hs3,ht3,he,hx,hk⟩

theorem route (h : Core p) (hh : ShortPair p) : First p ∨ Second p := by
  obtain ⟨s,t,a,d,hs,ha,hd,hn,hb,hs3,ht3,he,hx,hk⟩ := linked h hh
  have hi : d ∣ 4*d*a := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have hne := off_diagonal h (by omega) hn (hi.trans hx) (hi.trans hk)
  rcases lt_or_gt_of_ne hne with hst|hst
  · have hlt := Nat.mul_lt_mul_of_pos_left hst (show 0 < s by omega)
    exact .inl ⟨s,a,d,⟨hd,hn,ha,hb,hs3,by rw [sq];omega,⟨t,he.symm⟩⟩,hs,hx⟩
  · have hlt := Nat.mul_lt_mul_of_pos_right hst (show 0 < t by omega)
    exact .inr ⟨t,a,d,⟨hd,hn,ha,hb,ht3,by rw [sq];omega,⟨s,by rw [mul_comm t,he]⟩⟩,hk⟩

theorem exact (h : Core p) : Sol p ↔ First p ∨ Second p := by
  rw [sol_iff_short_pair h.prime h.survives.1 h.noII]
  refine ⟨route h,fun hh => ?_⟩
  apply (sol_iff_short_pair h.prime h.survives.1 h.noII).mp
  exact hh.elim (First.sol h.prime.pos) (Second.sol h.prime.pos)

/-- Open goal. The other row is discharged whenever the first hits. -/
def Remaining : Prop := ∀ p, Core p → ¬ First p → Second p

theorem conjecture_iff_remaining : Conjecture ↔ Remaining := by
  rw [conjecture_iff_pointwise]
  constructor
  · intro hc p h hn
    exact (route h (hc p h.prime h.survives h.noII h.sparse)).resolve_left hn
  · intro hc p hp hr hn hsp
    apply (sol_iff_short_pair hp hr.1 hn).mp
    by_cases h : One.UnitHit p
    · exact h.sol hp.pos
    have core : Core p := ⟨hp,hr,hsp,hn,h⟩
    by_cases hf : First p
    · exact hf.sol hp.pos
    exact (hc p core hf).sol hp.pos

end ESC.Leaves
