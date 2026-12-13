module

public import ESC.Seven
public import ESC.NormDivisor

@[expose] public section

/-! The strict offset-dependent bound in the two remaining tasks. -/

namespace ESC.Frontier

open Leaves

variable {p t d u a v : ℕ}

def Cut (p t : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → 4*r ∣ p*t+1 → 44*(t+8)*r^2 < t*p^2

theorem Cut.small (h : Cut p t) : PrimeBound.SmallFactors p t := by
  intro r hr hrd
  have hlt := h r hr hrd
  apply Nat.lt_of_mul_lt_mul_left (a:=t)
  linarith only [hlt,Nat.zero_le (r^2)]

/-- For the analytic rectangle the stronger cutoff costs no pairs. -/
theorem box (ht : 19 ≤ t) (h : Dedekind.Box p d t a v) : Cut p t := by
  intro r hr hrd
  have ha := h.left
  have hl := h.lower
  have hav := h.order
  rw [h.eqn,mul_assoc 4 d a,mul_assoc 4 (d*a) v] at hrd
  have hdiv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hrd
  have hd : 64*r^2 ≤ p^2 := by
    rcases hr.dvd_mul.mp hdiv with hda|hv
    · rcases hr.dvd_mul.mp hda with hd|ha'
      · have := Nat.le_of_dvd (by omega : 0 < d) hd
        have := Nat.le_mul_of_pos_right (10*d) (show 0 < a by omega)
        have := h.upper
        convert Nat.pow_le_pow_left (show 8*r ≤ p by omega) 2 using 1
        ring
      · have := Nat.le_of_dvd (by omega : 0 < a) ha'
        exact (Nat.mul_le_mul (show 64 ≤ 16*d by omega)
          (Nat.pow_le_pow_left (by omega : r ≤ v) 2)).trans h.right
    · exact (Nat.mul_le_mul (show 64 ≤ 16*d by omega)
        (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < v) hv) 2)).trans h.right
  have h1 := Nat.mul_lt_mul_of_pos_right (show 44*(t+8)<t*64 by omega)
    (show 0 < r^2 from pow_pos hr.pos _)
  exact lt_of_lt_of_le h1 (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hd)

/-- The only unknown here is existence of an offset and a divisor. -/
def Need (i : ℕ) : Prop :=
  ∀ p, Core p → ¬ First p → p%5 = i → (i = 1 → ¬ SmallRoot.Pattern p) →
    ∃ t, 19 ≤ t ∧ t%4 = 3 ∧ 11*t^2 < p^2 ∧ Cut p t ∧
      ∃ D : ℕ, D ∣ ((p*t+1)/4)^2 ∧ t^2 < 4*D ∧ D < (p*t+1)/4 ∧ t ∣ 4*D+1

theorem need_iff (i : ℕ) : Need i ↔ PrimeBound.Need i := by
  constructor
  · intro hn p hc hf h5 hs
    obtain ⟨t,ht,ht4,hb,hcut,hD⟩ := hn p hc hf h5 hs
    exact ⟨t,ht,ht4,hb,hcut.small,hD⟩
  · intro hn p hc hf h5 hs
    obtain ⟨t,ht,ht4,hb,_,D,hd,hl,hu,hcD⟩ := hn p hc hf h5 hs
    refine ⟨t,ht,ht4,hb,?_,D,hd,hl,hu,hcD⟩
    have hmod : p%4 = 1 := by have hm := hc.mordell; simp [Mordell] at hm;omega
    have h4 : (p*t)%4 = 3 := by rw [Nat.mul_mod,hmod,ht4]
    have he : p*t+1 = 4*1*1*((p*t+1)/4) := by omega
    have hh := (Unitary.iff_opposite hc hf).mpr (Encounter.of_divisor he hd hcD)
    exact fun _ => Seven.small8 ht hc.mordell hh

theorem conjecture_iff : Conjecture ↔ Need 1 ∧ Need 4 := by
  rw [need_iff,need_iff,PrimeBound.conjecture_iff]

end ESC.Frontier
