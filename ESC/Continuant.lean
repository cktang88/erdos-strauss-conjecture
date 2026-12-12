module

public import ESC.One

@[expose] public section

/-! Regular continuants for the unit quotient and a restriction on
rotating a length-three minus continued fraction at a fixed numerator. -/

namespace ESC.Continuant

open scoped NumberTheorySymbols
open ESC.One

variable {p u r t v d x y : ℕ}

/-- Regular continued fraction numerator on five entries. -/
def K (a b c d e : ℕ) : ℕ :=
  a*(b*(c*(d*e+1)+e)+(d*e+1))+(c*(d*e+1)+e)

/-- The initial digit may be zero. The other four are positive,
and the terminal digit is at least two. -/
theorem regular_iff (hp : p%4 = 1) :
    UnitHit p ↔ ∃ a b c : ℕ, b%4 = 1 ∧ c%4 = 2 ∧ p = K a 1 b 1 c := by
  rw [iff_family hp]
  constructor
  · rintro ⟨_ | a,r,t,hu,hr,ht,h⟩
    · omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    refine ⟨a,b,c,by omega,by omega,?_⟩
    unfold K
    linarith only [h]
  · rintro ⟨a,b,c,hb,hc,rfl⟩
    refine ⟨a+1,c+1,b+2,by omega,by omega,by omega,?_⟩
    unfold K
    ring

/-- A nontrivial cyclic shift of the three minus digits keeps p
as numerator. No congruences are imposed on the shifted word. -/
def Rotate (p u r t : ℕ) : Prop :=
  p+t+u = t*r*u ∨ p+r+t = r*u*t

theorem rotate_iff (h : Family p u r t) : Rotate p u r t ↔ t = r ∨ t = u := by
  obtain ⟨_,_,_,he⟩ := h
  unfold Rotate
  constructor
  · rintro (h'|h')
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl)
    · left; linarith
    · right; linarith

private theorem bad_divisor (hp : p%8 = 1) (ht : t%4 = 3)
    (h : p+v+t = v*t*t) : ∃ d : ℕ, d%4 = 3 ∧ d ∣ p+1 := by
  have hsq : (t*t)%8 = 1 := by
    rw [Nat.mul_mod]
    rcases (show t%8 = 3 ∨ t%8 = 7 by omega) with h'|h' <;> rw [h']
  have hm : (p+v+t)%8 = v%8 := by
    rw [h,mul_assoc,Nat.mul_mod,hsq,mul_one,Nat.mod_mod]
  have h7 : t%8 = 7 := by omega
  let d := t/2
  have eq : t = 2*d+1 := by unfold d; omega
  refine ⟨d,by unfold d; omega,?_⟩
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left d 2)).mpr
  refine ⟨2*v*(t+1),?_⟩
  rw [eq] at h ⊢
  linarith only [h]

theorem rotation_obstruction (hp : p%8 = 1) (h : Family p u r t)
    (hr : Rotate p u r t) : ∃ d : ℕ, d%4 = 3 ∧ d ∣ p+1 := by
  have ht := h.2.2.1
  have he := h.2.2.2
  rcases (rotate_iff h).mp hr with h'|h'
  · subst r
    exact bad_divisor hp ht he
  · subst u
    exact bad_divisor hp ht (v:=r) (by linarith only [he])

theorem no_rotation (hp : p%8 = 1) (h : Family p u r t)
    (he : p+1 = x^2+y^2) (hc : x.Coprime y) : ¬ Rotate p u r t := by
  intro hr
  obtain ⟨d,hd,hdiv⟩ := rotation_obstruction hp h hr
  have hj : J(-1 | d) = -1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),jacobiSym.one_left,
      ZMod.χ₄_nat_three_mod_four hd,mul_one]
  obtain ⟨q,hq,hqd,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have : Fact q.Prime := ⟨hq⟩
  have hqdiv : (q:ℤ) ∣ (x:ℤ)^2 - (-1)*(y:ℤ)^2 := by
    rw [neg_one_mul,sub_neg_eq_add]
    exact_mod_cast (show q ∣ x^2+y^2 by rw [←he];exact hqd.trans hdiv)
  obtain ⟨hx,hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one hjq hqdiv
  exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd (by exact_mod_cast hx) (by exact_mod_cast hy))

/-- A concrete hit with no numerator-preserving minus rotation
at any hit for this same input. -/
theorem example_583801 :
    Family 583801 6346 31 3 ∧
    ∀ U R T, Family 583801 U R T → ¬ Rotate 583801 U R T := by
  refine ⟨by unfold Family; decide, ?_⟩
  intro U R T f
  exact no_rotation (by decide) f (x:=151) (y:=749) (by decide) (by decide)

end ESC.Continuant
