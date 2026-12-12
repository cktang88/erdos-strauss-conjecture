module

public import ESC.Saturation
public import ESC.Transfer

@[expose] public section

/-!
# Local obstruction to adaptive choices of shifts

The input is a bound on the possible residues of the divisors at a single
shift. The progression argument and its conditional extension in
research/Adaptive.md are separate from these unconditional local lemmas.
-/

namespace ESC.Adaptive

variable {h t p x : ℕ}

/-- Exclude the two positive exponent differences in a pair of residues. -/
def Avoid (h : ℕ) {t : ℕ} (z : ZMod t) : Prop :=
  ∀ d e : ℕ, d ∣ h → e ∣ h → ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
    (d : ZMod t)*z^i + e ≠ 0

private theorem no_base_pair (ht : t+1 = 4*h) {d e : ℕ}
    (hd : d ∣ h) (he : e ∣ h) : (d : ZMod t) + e ≠ 0 := by
  have hh : 0 < h := by omega
  have hd' := Nat.le_of_dvd hh hd
  have he' := Nat.le_of_dvd hh he
  have hd0 := Nat.pos_of_dvd_of_pos hd hh
  rw [ne_eq, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem avoid_one (ht : t+1 = 4*h) : Avoid h (1 : ZMod t) := by
  intro d e hd he i _ _
  rw [one_pow, mul_one]
  exact no_base_pair ht hd he

private theorem no_pair {z : ZMod t} (ht : t+1 = 4*h)
    (hz : IsUnit z) (ha : Avoid h z) {d e : ℕ} (hd : d ∣ h) (he : e ∣ h)
    {i j : ℕ} (hi : i ≤ 2) (hij : j ≤ i) :
    (d : ZMod t)*z^i + e*z^j ≠ 0 := by
  have hne : (d : ZMod t)*z^(i-j) + e ≠ 0 := by
    rcases eq_or_lt_of_le hij with hj|hj
    · rw [hj, Nat.sub_self, pow_zero, mul_one]
      exact no_base_pair ht hd he
    exact ha d e hd he _ (by omega) (by omega)
  intro eq
  apply hne
  apply (hz.pow j).mul_left_injective
  dsimp only
  rw [zero_mul, add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  exact eq

/-- Two particular residues suffice. When the cofactor is composite this
version excludes certificates using the same exponent on all its factors. -/
theorem no_opposite (ht : t+1 = 4*h) {z c u : ZMod t}
    (hz : IsUnit z) (ha : Avoid h z)
    (hd : ∃ d i : ℕ, d ∣ h ∧ i ≤ 2 ∧ c*u = (d : ZMod t)*z^i)
    (he : ∃ e j : ℕ, e ∣ h ∧ j ≤ 2 ∧ c*(-u) = (e : ZMod t)*z^j) : False := by
  obtain ⟨d,i,hd,hi,hdi⟩ := hd
  obtain ⟨e,j,he,hj,hej⟩ := he
  have eq : (d : ZMod t)*z^i + e*z^j = 0 := by
    rw [← hdi, ← hej, mul_neg, add_neg_cancel]
  rcases le_total j i with hl|hl
  · exact no_pair ht hz ha hd he hi hl eq
  exact no_pair ht hz ha he hd hj hl ((add_comm ..).trans eq)

/-- Every fixed-denominator branch fails if one common scaling puts the
divisor support inside three consecutive translates of the base support. -/
theorem no_offset (hp : 0 < p) (ht : t+1 = 4*h) (hx : p+t = 4*x)
    (hc : t.Coprime (p*x)) {z c : ZMod t} (hz : IsUnit z) (ha : Avoid h z)
    (cover : ∀ u ∈ divisorSupport t (p*x),
      ∃ d i : ℕ, d ∣ h ∧ i ≤ 2 ∧ c*u = (d : ZMod t)*z^i) :
    ¬ AtOffset p t := by
  intro hit
  obtain ⟨u,hu,hne⟩ := (atOffset_iff_opposite hp hx hc).mp hit
  exact no_opposite ht hz ha (cover u hu) (cover (-u) hne)

/-- The first power alone would suffice to exclude the dual test.
This also applies to the auxiliary input 1 in the factor row. -/
theorem no_dual (ht : t+1 = 4*h) (ha : Avoid h (p : ZMod t))
    {r : ℕ} (hr : r ∣ h^2) : ¬ t ∣ p+4*r := by
  rw [sq] at hr
  obtain ⟨d,b,hd,hb,rfl⟩ := Nat.dvd_mul.mp hr
  obtain ⟨e,he⟩ := hb
  have he' : e ∣ h := ⟨b,he.trans (mul_comm ..)⟩
  intro hv
  apply ha e d he' hd 1 (by decide) (by decide)
  rw [pow_one, ← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right t d)).mpr
  have eq : e*p+d+t*d = e*(p+4*(d*b)) := by
    linarith only [congrArg (· * d) ht, congrArg (· * d) he]
  rw [eq]
  exact dvd_mul_of_dvd_right hv _

end ESC.Adaptive
