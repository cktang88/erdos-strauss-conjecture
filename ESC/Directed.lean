module

public import ESC.Refinement

@[expose] public section

/-! A forward expansion tree has only leaves of the same prescribed denominator. -/
namespace ESC.Directed

open Refinement

inductive Tree (L : ℕ) : ℕ → Prop
  | done : Tree L L
  | fork (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
      Tree L (k*(a+1)) → Tree L (k*a*(a+1)) → Tree L (k*a)

def Closed (L : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ L → q-1 ∣ L

variable {n L r : ℕ}

theorem Tree.dvd (h : Tree L n) : n ∣ L := by
  induction h with
  | done => exact dvd_refl _
  | fork k a _ _ _ _ _ right => exact (dvd_mul_right ..).trans right

theorem Tree.expand (h : Tree L n) :
    ∃ c : ℕ, L=n*c ∧ Path (one n) (c • one L) := by
  induction h with
  | done => exact ⟨1,by simp,by rw [one_nsmul];exact Path.refl _⟩
  | fork k a hk ha _ _ left right =>
    obtain ⟨x,hx,px⟩ := left
    obtain ⟨y,hy,py⟩ := right
    refine ⟨x+y,?_,?_⟩
    · have h : x=a*y := Nat.eq_of_mul_eq_mul_left
        (show 0 < k*(a+1) by positivity) (by rw [←hx,hy];ring)
      rw [hy,h];ring
    · rw [add_nsmul]
      exact (Path.split k a hk ha).trans (px.add py)

/-- Choose the least prime dividing the remaining number of leaves.
Its predecessor is already available in the current denominator. -/
theorem grow (hc : Closed L) (hl : 0 < L) (eq : L=n*r) : Tree L n := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    by_cases h : r=1
    · rw [h,mul_one] at eq
      rw [←eq]; exact Tree.done
    let q := r.minFac
    have hq : q.Prime := Nat.minFac_prime h
    have hq2 := hq.two_le
    have hr := Nat.pos_of_mul_pos_left (show 0 < n*r by omega)
    have hd : q ∣ r := Nat.minFac_dvd r
    have hs := hc q hq (hd.trans ⟨n,by rw [eq,mul_comm]⟩)
    rw [eq] at hs
    have co : r.Coprime (q-1) := Nat.coprime_of_lt_minFac (by omega) (show q-1 < q by omega)
    obtain ⟨k,hk⟩ := co.symm.dvd_of_dvd_mul_right hs
    obtain ⟨b,hb⟩ := hd
    have hb' := Nat.pos_of_mul_pos_left (show 0 < q*b by omega)
    have hn := Nat.pos_of_mul_pos_right (show 0 < n*r by omega)
    have hk' := Nat.pos_of_mul_pos_left (show 0 < (q-1)*k by omega)
    rw [hk,mul_comm]
    apply Tree.fork k (q-1) hk' (by omega)
    · apply ih ((q-1)*b) (by rw [hb];exact Nat.mul_lt_mul_of_pos_right (by omega) hb')
      rw [eq,hk,hb,show q-1+1=q by omega];ring
    · apply ih b (by rw [hb];simpa using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) hb')
      rw [eq,hk,hb,show q-1+1=q by omega];ring

theorem criterion (hl : 0 < L) : (∀ n : ℕ, n ∣ L → Tree L n) ↔ Closed L := by
  constructor
  · intro all q hq hd
    obtain ⟨n,h⟩ := hd
    have hn := Nat.pos_of_mul_pos_left (show 0 < q*n by omega)
    have ht := all n ⟨q,h.trans (mul_comm ..)⟩
    cases ht with
    | done =>
      have he : L*1=L*q := by rw [mul_one];exact h.trans (mul_comm ..)
      exact False.elim (hq.ne_one (Nat.eq_of_mul_eq_mul_left hl he).symm)
    | fork k a _ ha _ right =>
      have hd' : a+1 ∣ q := by
        apply Nat.dvd_of_mul_dvd_mul_left hn
        rw [mul_comm (k*a) q,←h]
        exact right.dvd
      have he := (hq.eq_one_or_self_of_dvd (a+1) hd').resolve_left (by omega)
      rw [show q-1=a by omega]
      exact (dvd_mul_left a k).trans ⟨q,h.trans (mul_comm ..)⟩
  · rintro h n ⟨r,hr⟩
    exact grow h hl hr

end ESC.Directed
