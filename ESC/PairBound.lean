module

public import ESC.Endpoints
public import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

namespace ESC

open scoped NumberTheorySymbols

/-- The quadratic character at all positive integers below 11 is fixed
by the six Mordell classes. The numerator need not be squarefree. -/
theorem Mordell.small_symbol {p d : ℕ} (hm : Mordell p) (hd : 0 < d) (hl : d < 11) :
    J(d | p) = 1 := by
  simp [Mordell] at hm
  have h₄ : p%4 = 1 := by omega
  have h₂ : J(2 | p) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have h₃ : J(3 | p) = 1 := by
    change J((3 : ℕ) | p) = 1
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (b := 3) h₄ (by decide),
      jacobiSym.mod_left]
    rw [show (p:ℤ) % (3:ℕ) = 1 by omega]
    norm_num
  have h₅ : J(5 | p) = 1 := by
    change J((5 : ℕ) | p) = 1
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (b := 5) h₄ (by decide),
      jacobiSym.mod_left]
    rcases (by omega : (p:ℤ) % (5:ℕ) = 1 ∨ (p:ℤ) % (5:ℕ) = 4) with h|h <;>
      rw [h] <;> norm_num
  have h₇ : J(7 | p) = 1 := by
    change J((7 : ℕ) | p) = 1
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (b := 7) h₄ (by decide),
      jacobiSym.mod_left]
    rcases (by omega : (p:ℤ) % (7:ℕ) = 1 ∨ (p:ℤ) % (7:ℕ) = 2 ∨
      (p:ℤ) % (7:ℕ) = 4) with h|h|h <;> rw [h] <;> norm_num
  have h₆ := jacobiSym.mul_left 2 3 p
  have h₈ := jacobiSym.mul_left 4 2 p
  have h₉ := jacobiSym.mul_left 3 3 p
  have h₁₀ := jacobiSym.mul_left 2 5 p
  have hf := jacobiSym.mul_left 2 2 p
  norm_num [h₂,h₃,h₅] at h₆ h₉ h₁₀ hf
  norm_num [h₂,hf] at h₈
  interval_cases d <;> norm_num [h₂,h₃,h₅,h₇,h₆,h₈,h₉,h₁₀,hf]

/-- A lower bound L for the first nonresidue shortens the whole pair
search. This holds for each witness, with no assumption of Type II failure. -/
theorem linear_pair_bound {p u a s v L : ℕ} (hp : p.Prime) (hm : p%4 = 1)
    (hs : 0 < s) (hlt : s < p)
    (hv : s*v = a*p+u) (hd : 4*u*a ∣ s+p)
    (hL : ∀ d : ℕ, 0 < d → d < L → J(d | p) = 1) :
    2*L*u*a < p := by
  obtain ⟨d,hd⟩ := hd
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
  have cop : s.Coprime u := by
    have hsp := Nat.coprime_of_lt_prime hs.ne' hlt hp
    exact (Nat.coprime_self_add_right.mpr hsp.symm).of_dvd_right ⟨4*a*d,by rw [hd]; ring⟩
  have div : s ∣ 4*a^2*d+1 := by
    apply cop.dvd_of_dvd_mul_left
    exact ⟨a+v, by linarith only [hv,congrArg (· * a) hd]⟩
  obtain ⟨e,he⟩ := div
  have hJ := typeI_sign hm hd' (show 4*d ∣ s+p from ⟨u*a,by rw [hd]; ring⟩) he.symm
  have hb : L ≤ d := by
    by_contra! hh
    have := hL d hd' hh
    omega
  calc
    2*L*u*a ≤ 2*d*u*a := by gcongr
    _ < p := by linarith

def ShortPair (p : ℕ) : Prop :=
  ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ u.Coprime a ∧ 22*u*a < p ∧ ¬ u*a ∣ p/4 ∧
      19 ≤ s ∧ s < p ∧ s ∣ a*p+u ∧ 4*u*a ∣ s+p

/-- At every remaining prime a complete test needs only products
u*a < p/22. Divisors s of each linear form must still be tested. -/
theorem sol_iff_short_pair {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) :
    Sol p ↔ ShortPair p := by
  constructor
  · intro h
    obtain ⟨u,a,s,hu,ha,hc,_,hb,hs,hlt,⟨v,hv⟩,hd⟩ := (sol_iff_pairHit hp hr hn).mp h
    have hm := hr.mod_eight
    have hbound := linear_pair_bound hp (by omega) (by omega : 0 < s) hlt
      hv.symm hd (L := 11) (fun _ => hr.1.1.small_symbol)
    exact ⟨u,a,s,hu,ha,hc,hbound,hb,hs,hlt,⟨v,hv⟩,hd⟩
  · rintro ⟨u,a,s,hu,ha,_,_,_,_,_,hdiv,hd⟩
    exact sol_of_sieve_divisor hp.pos hu ha (dvd_refl p) hdiv hd

/-- The universal goal after applying all filters. -/
def Pointwise : Prop :=
  ∀ p : ℕ, p.Prime → FourthResidual p → ¬ QuickII (p/4) → Sparse p → ShortPair p

theorem conjecture_iff_pointwise : Conjecture ↔ Pointwise := by
  rw [conjecture_iff_focus]
  constructor
  · intro h p hp hr hn hsp
    exact (sol_iff_short_pair hp hr.1 hn).mp
      ((sol_iff_isolated hp hr.1 hn).mpr (h p hp hr hn hsp))
  · intro h p hp hr hn hsp
    exact (sol_iff_isolated hp hr.1 hn).mp
      ((sol_iff_short_pair hp hr.1 hn).mpr (h p hp hr hn hsp))

end ESC
