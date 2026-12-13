module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! Specialization of the two congruences in Adeel-19U's G enumeration
at a large prime divisor of the reciprocal row. -/

namespace ESC.LargeG

variable {p q t k a e : ℕ}

private theorem quotient_lt (hk : k ∣ 6) (ha : a ∣ k) (he : 4*k ∣ e+1)
    (hq : 1 < q) {L : ℕ} (hL : a + k/a*q = e*L) : L < q := by
  have hk0 := Nat.pos_of_dvd_of_pos hk (by decide)
  have hak := Nat.le_of_dvd hk0 ha
  have hl := Nat.le_of_dvd (by omega : 0 < e+1) he
  have hkq := Nat.mul_le_mul_right q (Nat.div_le_self k a)
  have hlt : k < k*q := by simpa using Nat.mul_lt_mul_of_pos_left hq hk0
  by_contra! h
  have heq := Nat.mul_le_mul_right q (show 2*k ≤ e by omega)
  have heL := Nat.mul_le_mul_left e h
  linarith

/-- In the direct orientation the quotient would be a*t. This would make
4 divide (k/a)*q although k/a divides 6 and q is odd. -/
theorem not_direct (hk : k ∣ 6) (ha : a ∣ k) (hd : e ∣ a + k/a*q)
    (he : 4*k ∣ e+1) (ht : t%4=3) (hq : q.Prime) (hbig : 6*t < q)
    (hp : q ∣ p*t+1) : ¬ q ∣ p+e := by
  intro hx
  obtain ⟨L,hL⟩ := hd
  have hLq := quotient_lt hk ha he hq.one_lt hL
  have hak := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hk (by decide)) ha
  have hat := lt_of_le_of_lt (Nat.mul_le_mul_right t (hak.trans
    (Nat.le_of_dvd (by decide : 0 < 6) hk))) hbig
  have het : e*t ≡ 1 [MOD q] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hx).mul_right t
    rw [add_mul,zero_mul] at h
    exact (Nat.ModEq.refl (p*t)).add_left_cancel
      (h.trans (Nat.modEq_zero_iff_dvd.mpr hp).symm)
  have hel : e*L ≡ a [MOD q] := by
    rw [← hL]
    simp
  have hla : L ≡ a*t [MOD q] := by
    calc
      L ≡ e*t*L [MOD q] := by simpa using (het.mul_right L).symm
      _ = e*L*t := by ring
      _ ≡ a*t [MOD q] := hel.mul_right t
  have hl := hla.eq_of_lt_of_lt hLq hat
  have h4e : 4 ∣ e+1 := (Nat.dvd_mul_right _ _).trans he
  have h4 : e*t ≡ 1 [MOD 4] := by
    change (e*t)%4 = 1%4
    rw [Nat.mul_mod,ht,show e%4=3 by omega]
  have hdiv : 4 ∣ k/a*q := by
    have h : a + k/a*q ≡ a + 0 [MOD 4] := by
      rw [hL,hl,show e*(a*t) = a*(e*t) by ring]
      simpa using h4.mul_left a
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl a).add_left_cancel h)
  have hc : Nat.Coprime 4 q := (Nat.coprime_of_lt_prime (by decide) (by omega) hq).symm
  exact (by decide : ¬ 4 ∣ 6) ((hc.dvd_of_dvd_mul_right hdiv).trans
    ((Nat.div_dvd_of_dvd ha).trans hk))

/-- The inverse orientation recovers the offset uniquely. -/
theorem inverse_iff (hk : k ∣ 6) (ha : a ∣ k) (hd : e ∣ a + k/a*q)
    (he : 4*k ∣ e+1) (ht : t%4=3) (hq : q.Prime) (hbig : 6*t < q)
    (hp : q ∣ p*t+1) : q ∣ p*e+1 ↔ e=t := by
  refine ⟨fun hi => ?_,fun h => h.symm ▸ hp⟩
  have htq : e ≡ t [MOD q] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hp).mul_right e
    have h' := (Nat.modEq_zero_iff_dvd.mpr hi).mul_right t
    rw [add_mul,one_mul,zero_mul] at h h'
    rw [show p*e*t=p*t*e by ring] at h'
    exact (Nat.ModEq.refl (p*t*e)).add_left_cancel (h.trans h'.symm)
  have h4e : 4 ∣ e+1 := (Nat.dvd_mul_right _ _).trans he
  have h4 : e ≡ t [MOD 4] := by change e%4=t%4;omega
  have hc : Nat.Coprime 4 q := (Nat.coprime_of_lt_prime (by decide) (by omega) hq).symm
  have heq := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h4,htq⟩
  by_cases hsmall : e < 4*q
  · exact heq.eq_of_lt_of_lt hsmall (by omega)
  have hk0 := Nat.pos_of_dvd_of_pos hk (by decide)
  have hk6 := Nat.le_of_dvd (by decide : 0 < 6) hk
  have ha0 := Nat.pos_of_dvd_of_pos ha hk0
  have hak := Nat.le_of_dvd hk0 ha
  have hu := Nat.mul_le_mul_right q ((Nat.div_le_self k a).trans hk6)
  obtain ⟨L,hL⟩ := hd
  have hL1 : L = 1 := by
    have h2 : L < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left e h
      omega
    have h0 : L ≠ 0 := by intro hh;rw [hh,mul_zero] at hL;omega
    omega
  rw [hL1,mul_one] at hL
  have hae : e ≡ a [MOD q] := by
    rw [← hL]
    simp
  have hat := (hae.symm.trans htq).eq_of_lt_of_lt (by omega) (by omega)
  have hka : k/a ≤ 2 := by
    have h := Nat.mul_le_mul_right (k/a) (show 3 ≤ a by omega)
    rw [Nat.mul_div_cancel' ha] at h
    omega
  have := Nat.mul_le_mul_right q hka
  omega

theorem orientation (hk : k ∣ 6) (ha : a ∣ k) (hd : e ∣ a + k/a*q)
    (he : 4*k ∣ e+1) (ht : t%4=3) (hq : q.Prime) (hbig : 6*t < q)
    (hp : q ∣ p*t+1) : (¬ q ∣ p+e) ∧ (q ∣ p*e+1 ↔ e=t) :=
  ⟨not_direct hk ha hd he ht hq hbig hp, inverse_iff hk ha hd he ht hq hbig hp⟩

/-- In this range a G witness for the chosen prime is exactly a pair
on the original reciprocal row satisfying the smaller congruence. -/
theorem witness_iff (ht : t%4=3) (hq : q.Prime) (hbig : 6*t < q)
    (hp : q ∣ p*t+1) :
    (∃ k a e : ℕ, k ∣ 6 ∧ a ∣ k ∧ e ∣ a + k/a*q ∧ 4*k ∣ e+1 ∧
      (q ∣ p+e ∨ q ∣ p*e+1)) ↔
    ∃ k a : ℕ, k ∣ 6 ∧ a ∣ k ∧ t ∣ a + k/a*q ∧ 4*k ∣ t+1 := by
  constructor
  · rintro ⟨k,a,e,hk,ha,hd,he,h⟩
    obtain ⟨hno,hiff⟩ := orientation hk ha hd he ht hq hbig hp
    obtain rfl := hiff.mp (h.resolve_left hno)
    exact ⟨k,a,hk,ha,hd,he⟩
  · rintro ⟨k,a,hk,ha,hd,he⟩
    exact ⟨k,a,t,hk,ha,hd,he,Or.inr hp⟩

/-- Just below the cutoff, the direct entry k=a=6, e=q+6 works
whenever q+1=6t and q divides pt+1. -/
theorem boundary (ht : t%4=3) (hq : q+1=6*t) (hp : q ∣ p*t+1) :
    q+6 ∣ 6 + 6/6*q ∧ 4*6 ∣ (q+6)+1 ∧ q ∣ p+(q+6) := by
  have h : q ∣ p*q + (p+6) := by
    rw [show p*q + (p+6) = (p*t+1)*6 by linarith only [congrArg (p * ·) hq]]
    exact dvd_mul_of_dvd_left hp _
  have h' := (Nat.dvd_add_right (Nat.dvd_mul_left q p)).mp h
  refine ⟨by simp [add_comm],by omega,?_⟩
  rw [show p+(q+6) = p+6+q by omega]
  exact Nat.dvd_add h' (dvd_refl _)

theorem example_1201 :
    Nat.Prime 1201 ∧ 1201%24=1 ∧ Nat.Prime 17 ∧ 17+1=6*3 ∧
    17 ∣ 1201*3+1 ∧ 17 ∣ 1201+(17+6) := by
  decide +kernel

end ESC.LargeG
