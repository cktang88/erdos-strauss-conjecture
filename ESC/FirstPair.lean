module

public import ESC.UnitSquare
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-! Positive examples at the first product not dividing (p-1)/4.
No exclusion of all Type II solutions is assumed or asserted. -/

namespace ESC.FirstPair

/-- Solve two divisibility conditions at once, inside the class 1 modulo H.
Here s=H-1. The choice of the progression does not use a prior solution. -/
theorem progression {H q : ℕ} (hH : 840 ∣ H) (hpos : 0 < H)
    (hq : q.Prime) (hc : ¬ q ∣ H-1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≡ 1 [MOD H] ∧
      H-1 ∣ p+q ∧ 4*q ∣ H-1+p := by
  have hb := Nat.le_of_dvd hpos hH
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ H by omega)
  let s := H-1
  have hs : s = t+1 := by unfold s; omega
  have htq : 1 ≤ q*t := Nat.mul_pos hq.pos (by omega)
  let R := 1+H*(q*t-1)
  have step : R+s = H*q*t := by
    unfold R
    have e : H*(q*t-1+1) = H*(q*t) := by rw [Nat.sub_add_cancel htq]
    linarith only [e,hs,ht]
  have div : s ∣ R+q := by
    apply (Nat.dvd_add_iff_left (dvd_refl s)).mpr
    exact ⟨q*s,by
      have h : H*t+1 = s*s := by rw [ht,hs]; ring
      linarith only [step,congrArg (q * ·) h]⟩
  have hRH : R.Coprime H := by unfold R; simp
  have hRq : R.Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr _).symm
    intro hd
    exact hc ((Nat.dvd_add_iff_right hd).mpr ⟨H*t, by rw [step]; ring⟩)
  have hRs : R.Coprime s :=
    (Nat.coprime_self_add_right.mpr hRq).of_dvd_right div
  have hM : 0 < H*q*s := Nat.mul_pos (Nat.mul_pos hpos hq.pos) (by omega)
  obtain ⟨p,hn,hp,he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N hM.ne' ((hRH.mul_right hRq).mul_right hRs)
  have h4q : 4*q ∣ H*q := Nat.mul_dvd_mul (dvd_trans (by decide : 4 ∣ 840) hH) (dvd_refl q)
  refine ⟨p,hp,hn,?_,?_,?_⟩
  · apply (he.of_dvd (dvd_mul_of_dvd_left (Nat.dvd_mul_right H q) s)).trans
    unfold R Nat.ModEq
    simp
  · exact (((he.of_dvd (Nat.dvd_mul_left s (H*q))).add_right q).dvd_iff (dvd_refl s)).mpr div
  · rw [add_comm]
    exact (((he.of_dvd (dvd_mul_of_dvd_left h4q s)).add_right s).dvd_iff (dvd_refl (4*q))).mpr
      (step.symm ▸ dvd_mul_of_dvd_left h4q t)

/-- Choose H so q divides neither H nor H-1. -/
private theorem choose_modulus {q : ℕ} (hq : q.Prime) (hb : 7 < q) :
    ∃ H : ℕ, 0 < H ∧ 840*(q-1).factorial ∣ H ∧ ¬ q ∣ H ∧ ¬ q ∣ H-1 := by
  let B := 840*(q-1).factorial
  have hB : 840 ≤ B := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hqB : ¬ q ∣ B := by
    intro hd
    rcases hq.dvd_mul.mp hd with h|h
    · rw [show 840 = 2*2*2*3*5*7 by decide] at h
      simp only [hq.dvd_mul] at h
      rcases h with ((((h|h)|h)|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · exact (by omega : ¬ q ≤ q-1) (hq.dvd_factorial.mp h)
  by_cases h : q ∣ B-1
  · refine ⟨2*B,by omega,Nat.dvd_mul_left _ _,?_,?_⟩
    · intro ht
      exact hqB ((hq.dvd_mul.mp ht).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
    · intro ht
      have he := Nat.dvd_sub ht h
      rw [show 2*B-1-(B-1) = B by omega] at he
      exact hqB he
  · exact ⟨B,by omega,dvd_refl B,hqB,h⟩

/-- Every prime q>7 occurs as the least admissible product in ShortPair,
on arbitrarily large prime inputs. The explicit hit is (u,a)=(q,1).
Every Type II modulus and every Type I coefficient d are at least q. -/
theorem first_product {q : ℕ} (hq : q.Prime) (hb : 7 < q) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧
      (∀ m, 0 < m → m < q → m ∣ p/4) ∧ ¬ q ∣ p/4 ∧
      (∃ s, 19 ≤ s ∧ s < p ∧ s ∣ p+q ∧ 4*q ∣ s+p) ∧
      ShortPair p ∧ Sol p ∧
      (∀ u a s : ℕ, 0 < u → 0 < a → s ∣ a*p+u → 4*u*a ∣ s+1 → q ≤ s) ∧
      (∀ u a s d : ℕ, 0 < u → 0 < a → s ∣ a*p+u → s+p = 4*u*a*d → q ≤ d) := by
  obtain ⟨H,hpos,hd,hqH,hqs⟩ := choose_modulus hq hb
  have h840 := (Nat.dvd_mul_right 840 _).trans hd
  have hH := Nat.le_of_dvd hpos h840
  obtain ⟨p,hp,hl,he,hs,h4q⟩ := progression h840 hpos hq hqs (N+H+22*q)
  have h8 : p%840 = 1 := he.of_dvd h840
  have h4 : p = 4*(p/4)+1 := by omega
  have hd4 (m : ℕ) (hm : 0 < m) (hlm : m < q) : 4*m ∣ H :=
    dvd_trans (Nat.mul_dvd_mul (by decide : 4 ∣ 840) (Nat.dvd_factorial hm (by omega))) hd
  have hall (m : ℕ) (hm : 0 < m) (hlm : m < q) : m ∣ p/4 := by
    have hh := (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mp (he.of_dvd (hd4 m hm hlm)).symm
    rw [show p-1 = 4*(p/4) by omega] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hh
  have hnq : ¬ q ∣ p/4 := by
    intro hf
    have e := Nat.dvd_sub h4q (Nat.mul_dvd_mul_left 4 hf)
    rw [show H-1+p-4*(p/4) = H by omega] at e
    exact hqH (dvd_trans (Nat.dvd_mul_left q 4) e)
  have hsol := sol_of_sieve_divisor hp.pos hq.pos (by decide : 0 < 1) (dvd_refl p)
    (by simpa using hs : H-1 ∣ 1*p+q) (by simpa using h4q)
  refine ⟨p,hp,by omega,h8,hall,hnq,⟨H-1,by omega,by omega,hs,h4q⟩,
    ⟨q,1,H-1,hq.pos,by decide,Nat.coprime_one_right _,by omega,
      by simpa using hnq,by omega,by omega,by simpa using hs,by simpa using h4q⟩,hsol,?_,?_⟩
  · intro u a s hu ha hdv hm
    by_contra! hlt
    have hs' := Nat.pos_of_dvd_of_pos hdv (show 0 < a*p+u by positivity)
    exact typeII_avoid_one hu ha hdv hm
      (he.of_dvd (dvd_trans (Nat.dvd_mul_left s 4) (hd4 s hs' hlt)))
  · intro u a s d hu ha hdv hm
    by_contra! hlt
    have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by rw [← hm]; omega)
    exact typeI_avoid_one hp hu ha hdv hm (he.of_dvd (hd4 d hd' hlt))

end ESC.FirstPair
