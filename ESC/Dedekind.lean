module

public import ESC.PrimeBound

@[expose] public section

/-! Elementary consequences of a modular inverse in a prescribed rectangle.
The analytic count and the choice of a small nonresidue are separate. -/

namespace ESC.Dedekind

open scoped NumberTheorySymbols

variable {p q t a v : ℕ}

structure Box (p q t a v : ℕ) : Prop where
  lower : 11 ≤ q
  sign : J(q | p) = -1
  left : 4 ≤ a
  order : a < v
  primitive : a.Coprime v
  upper : 10*q*a ≤ p
  right : 16*q*v^2 ≤ p^2
  residue : t%4 = 3
  eqn : p*t+1 = 4*q*a*v

theorem Box.short (h : Box p q t a v) : t^2 < 4*q*a^2 := by
  have hx : (p*t)^2 < (4*q*a*v)^2 :=
    Nat.pow_lt_pow_left (by have := h.eqn; omega) (by decide)
  have hq := h.lower
  apply Nat.lt_of_mul_lt_mul_left (a:=p^2)
  calc
    _ = (p*t)^2 := by ring
    _ < (4*q*a*v)^2 := hx
    _ = (16*q*v^2)*(q*a^2) := by ring
    _ ≤ p^2*(q*a^2) := Nat.mul_le_mul_right _ h.right
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem Box.factors (h : Box p q t a v) : PrimeBound.SmallFactors p t := by
  have hq := h.lower
  have hv := h.order
  have hvp : 0 < v := by have := h.left; omega
  have ha := h.left
  have h1 : 44*v^2 < p^2 := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) h.right
  have h2 : 44*q^2 < p^2 := by
    have h10 : 10*q ≤ p := (Nat.le_mul_of_pos_right _ (by omega : 0 < a)).trans h.upper
    nlinarith only [Nat.pow_le_pow_left h10 2,show 0 < q^2 by positivity]
  intro r hr hd
  rw [h.eqn,mul_assoc 4 q a,mul_assoc 4] at hd
  have he := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd
  rcases hr.dvd_mul.mp he with hx | hx
  · rcases hr.dvd_mul.mp hx with hy | hy
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left 44
        (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hy) 2)) h2
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left 44
        (Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega) hy).trans hv.le) 2)) h1
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 44
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hx) 2)) h1

/-- All the large-offset size conditions and the exact remaining congruence. -/
theorem Box.candidate (h : Box p q t a v) :
    11*t^2 < p^2 ∧ PrimeBound.SmallFactors p t ∧
    q*a^2 ∣ ((p*t+1)/4)^2 ∧ t^2 < 4*(q*a^2) ∧ q*a^2 < (p*t+1)/4 ∧
    (t ∣ 4*(q*a^2)+1 ↔ t ∣ a+v) := by
  have hq := h.lower
  have hup := h.upper
  have ha := h.left
  have hmul : 2*a*q < p := by
    have : 0 < q*a := by positivity
    linarith only [hup,this]
  have hk : (p*t+1)/4 = q*a*v := by
    rw [h.eqn, mul_assoc 4 q a, mul_assoc 4, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨?_,h.factors,?_,?_,?_,?_⟩
  · calc
      _ ≤ q*t^2 := Nat.mul_le_mul_right _ hq
      _ ≤ q*(4*q*a^2) := Nat.mul_le_mul_left _ h.short.le
      _ = (2*a*q)^2 := by ring
      _ < p^2 := Nat.pow_lt_pow_left hmul (by decide)
  · rw [hk]; exact ⟨q*v^2,by ring⟩
  · rw [← mul_assoc]; exact h.short
  · rw [hk,sq,← mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h.order (by positivity)
  · rw [← mul_assoc]; exact Unitary.root_iff h.eqn

theorem Box.win (h : Box p q t a v) (hs : t ∣ a+v) : Unitary.HitAt p t := by
  have hq := h.lower
  have ha := h.left
  have hup := h.upper
  refine ⟨a,q,v,⟨hq,h.sign,by omega,?_,h.residue,h.short.le,
    (Unitary.root_iff h.eqn).mpr hs⟩,h.order,h.primitive,h.eqn⟩
  have : 0 < q*a := by positivity
  linarith only [hup,this]

/-- A successful pair has a small quotient and determines a divisor of a
fixed integer once that quotient has been specified. -/
theorem Box.encode (h : Box p q t a v) {u : ℕ} (hu : a+v = t*u) :
    q*a*u ≤ p ∧ ∃ s : ℕ, s ∣ p^2+4*q*u^2 ∧ s+p = 4*q*u*a := by
  have ha := h.left
  have hv := h.order
  have ht := h.residue
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < t*u)
  have hq := h.lower
  have hp : 0 < p := lt_of_lt_of_le (by positivity) h.upper
  have he : 4*q*a*v*u = p*(a+v)+u := by rw [← h.eqn, hu]; ring
  have hb : p ≤ 4*q*u*a := by
    refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < v)
    linarith only [he,show 0 ≤ p*a by positivity, Nat.zero_le u]
  have hb' : p ≤ 4*q*u*v := hb.trans (Nat.mul_le_mul_left _ hv.le)
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 4*v)
    have h₁ := Nat.mul_le_mul_left p (show a+v ≤ 2*v by omega)
    have h₂ : u ≤ 2*p*v := by
      have h₃ := Nat.le_mul_of_pos_left u (by omega : 0 < t)
      have h₄ := Nat.mul_le_mul_right v (show 2 ≤ 2*p by omega)
      omega
    linarith only [he,h₁,h₂]
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hb'
    refine ⟨s,⟨b,?_⟩,by omega⟩
    linarith only [congrArg (· * (4*q*u)) he,congrArg (· * (4*q*u*v)) hs,
      congrArg (· * (p+s)) hb,congrArg (· * p) hs,congrArg (· * p) hb]

theorem example_hit : Unitary.HitAt 534601 11407 := by
  have h : Box 534601 13 11407 3863 30358 :=
    ⟨by decide, by norm_num, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  exact h.win (by decide)

end ESC.Dedekind
