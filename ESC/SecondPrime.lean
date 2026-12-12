module

public import ESC.GlobalII

@[expose] public section

/-! Distinct negative prime factors after removing a specified factor
from the reciprocal row. -/

namespace ESC.SecondPrime

open scoped NumberTheorySymbols

variable {p q m t i j r L h : ℕ}

/-- The factor may equal q. The definition removes only one occurrence. -/
def Factor (p m j r : ℕ) : Prop :=
  r.Prime ∧ r ∣ m+p*j ∧ J(r | p) = -1

theorem row (eq : p*t+1 = 4*q*m) (j : ℕ) :
    p*(t+4*q*j)+1 = 4*q*(m+p*j) := by
  linarith only [eq]

theorem cofactor_sign (hp : Odd p) (hq : J(q | p) = -1)
    (eq : p*t+1 = 4*q*m) (j : ℕ) : J(((m+p*j : ℕ) : ℤ) | p) = -1 := by
  have he : J(((4*q*(m+p*j) : ℕ) : ℤ) | p) = J(1 | p) := by
    rw [← row eq j]
    apply jacobiSym.mod_left'
    push_cast
    simp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
    jacobiSym.mul_left, jacobiSym.at_four hp, hq, jacobiSym.one_left] at he
  linarith

theorem supply (hp : Odd p) (hq : J(q | p) = -1)
    (eq : p*t+1 = 4*q*m) (j : ℕ) : ∃ r, Factor p m j r := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  exact GlobalII.negative_prime (by omega : 0 < m+p*j) (cofactor_sign hp hq eq j)

/-- Two occurrences of the same prime force equal indices modulo that prime. -/
theorem period (eq : p*t+1 = 4*q*m)
    (hi : Factor p m i r) (hj : Factor p m j r) : r ∣ j-i := by
  have hn : ¬ r ∣ p := by
    intro h
    have hd := dvd_mul_of_dvd_right hi.2.1 (4*q)
    rw [← row eq i] at hd
    exact hi.1.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp hd)
  have hd := Nat.dvd_sub hj.2.1 hi.2.1
  rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hd
  exact (hi.1.dvd_mul.mp hd).resolve_left hn

/-- Every choice is injective in any interval of L successive indices. -/
theorem separated (eq : p*t+1 = 4*q*m)
    (hL : ∀ r : ℕ, r.Prime → J(r | p) = -1 → L ≤ r)
    (hi : Factor p m i r) (hj : Factor p m j r)
    (hlt : i < j) (hgap : j < i+L) : False := by
  have := hL r hi.1 hi.2.2
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (period eq hi hj)

theorem injective (eq : p*t+1 = 4*q*m)
    (hL : ∀ r : ℕ, r.Prime → J(r | p) = -1 → L ≤ r)
    (f : Fin L → ℕ) (hf : ∀ i, Factor p m i.val (f i)) : Function.Injective f := by
  intro i j h
  have hi := hf i
  have hj := hf j
  rw [h] at hi
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hl|he|hl
  · exact (separated eq hL hi hj hl (by omega)).elim
  · exact he
  · exact (separated eq hL hj hi hl (by omega)).elim

/-- The unused part lies below p and has positive sign. -/
theorem remainder (hp : Odd p) (hq : J(q | p) = -1)
    (eq : p*t+1 = 4*q*m) (ht : t < 4*q) (hp' : 1 < p)
    (hr : Factor p m j r) (hj : j < r) (hh : m+p*j = r*h) :
    0 < h ∧ h < p ∧ J(h | p) = 1 := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  have bound : m < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4*q)
    linarith only [eq, hp', Nat.mul_le_mul_left p ht]
  have hsign := cofactor_sign hp hq eq j
  rw [hh,Nat.cast_mul,jacobiSym.mul_left,hr.2.2] at hsign
  refine ⟨Nat.pos_of_mul_pos_left (show 0 < r*h by omega),?_,by linarith⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=r)
  linarith only [hh,bound,Nat.mul_le_mul_left p hj]

/-- Passing to the least row for r gives a strictly smaller index
exactly when the remaining cofactor q*h wraps past p. -/
theorem same_row (eq : p*t+1 = 4*q*m) (hp : 1 < p)
    (hr : Factor p m j r) (hh : m+p*j = r*h) :
    t+4*q*j < 4*r ↔ q*h < p := by
  have he := row eq j
  rw [hh] at he
  have hrp := hr.1.pos
  constructor
  · intro ht
    by_contra! bad
    linarith only [he,hp,Nat.mul_le_mul_left p ht,Nat.mul_le_mul_left (4*r) bad]
  · intro ht
    by_contra! bad
    linarith only [he,hrp,Nat.mul_le_mul_left p bad,Nat.mul_le_mul_left (4*r) ht]

end ESC.SecondPrime
