module

public import ESC.Character
public import ESC.Claims
public import ESC.Equivalence
public import ESC.Mordell
public import ESC.SieveDepth

@[expose] public section

namespace ESC

open scoped NumberTheorySymbols

theorem no_square_offset_of_modEq {p t : ℕ} (hp : p.Prime) (ho : Odd p)
    (hm : p ≡ 1 [MOD t]) : ¬ AtOffset (p^2) t := by
  rintro ⟨x,y,z,he,hx,hy,hz,eq⟩
  have hc : p.Coprime t := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show p % t = 1 % t from hm, ← Nat.gcd_rec]
    simp
  have hJ := square_shift_symbol hp ho he hc ⟨y,z,hy,hz,eq⟩
  have heq : J(p | t) = J(1 | t) := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show p % t = 1 % t from hm)
  rw [heq, jacobiSym.one_left] at hJ
  contradiction

/-- Simultaneous obstruction at the *same* prime. Both inputs have strict
solutions. Every offset through B fails for the square, both inputs defeat
the fixed rectangle, and two different sieve parameters escape B even
though the pair (1,1) already works at p. -/
theorem simultaneous_barriers (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p % 840 = 1 ∧ Strict p ∧ Strict (p^2) ∧
      (∀ t, 0 < t → t ≤ B → ¬ AtOffset (p^2) t) ∧
      ¬ Claims.possible p B ∧ ¬ Claims.possible (p^2) B ∧
      (∃ q : ℕ, q ∣ p+1 ∧ 4 ∣ q+1 ∧ 4 ∣ q+p) ∧
      (∀ u a s : ℕ, 0 < u → 0 < a → s ∣ a*p+u → 4*u*a ∣ s+1 → B < s) ∧
      (∀ u a s d : ℕ, 0 < u → 0 < a → s ∣ a*p+u → s+p = 4*u*a*d → B < d) := by
  let L := max B (Claims.period B)
  obtain ⟨p,hp,hN,h840,hm,hs,hq,hII,hI⟩ := unbounded_sieve_parameters L N
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hb : B ≤ L := le_max_left ..
  have hl : Claims.period B ≤ L := le_max_right ..
  have hper : p ≡ 1 [MOD Claims.period B] :=
    hm.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_factorial (Claims.period_pos B) hl) _)
  have hper₂ : p^2 ≡ 1 [MOD Claims.period B] := by simpa using hper.pow 2
  refine ⟨p,hp,hN,h840,strict_of_sol hp2 hs,strict_of_sol (by nlinarith : 2 < p^2)
    (by rw [sq]; exact hs.scale hp.pos),?_,Claims.progression_misses (by omega) hper,
    Claims.progression_misses (by nlinarith) hper₂,hq,?_,?_⟩
  · intro t ht hB
    exact no_square_offset_of_modEq hp (hp.odd_of_ne_two (by omega))
      (hm.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_factorial ht (hB.trans hb)) _))
  · exact fun u a s hu ha hd h => hb.trans_lt (hII u a s hu ha hd h)
  · exact fun u a s d hu ha hd h => hb.trans_lt (hI u a s d hu ha hd h)

end ESC
