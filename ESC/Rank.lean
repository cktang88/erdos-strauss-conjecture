module

public import ESC.Squarefree

@[expose] public section

/-!
# Exact windows at one squarefree coefficient

The localization holds for every positive d. For a squarefree nonresidue,
the hypotheses are the arithmetic part of `SquarefreeHit`.
-/

namespace ESC

/-- The two complementary factors and the multiplier have a bounded product. -/
theorem fixedD_product {p d a s e u : ℕ}
    (ha : 0 < a) (hlt : s < p)
    (he : s*e = 4*a^2*d+1) (hu : s+p = 4*a*d*u) :
    4*d^2*s*e*u^2 < (4*d+1)*p^2 := by
  have hb : 2*a*d*u < p := by linarith
  have hle : s*e ≤ (4*d+1)*a^2 := by
    have h : 0 < a^2 := by positivity
    linarith
  calc
    4*d^2*s*e*u^2 = 4*d^2*(s*e)*u^2 := by ring
    _ ≤ 4*d^2*((4*d+1)*a^2)*u^2 := by gcongr
    _ = (4*d+1)*(2*a*d*u)^2 := by ring
    _ < (4*d+1)*p^2 := by gcongr

/-- Each row determines an outer index and a divisor to try. Conversely,
the two factor equations alone recover the input divisibilities. -/
theorem fixedD_windows_iff {p d a s S E U : ℕ}
    (ha : 0 < a) (hs : 0 < s) (hlt : s < p)
    (hsize : (4*d+1)*p^2 ≤ 4*d^2*S*E*U^2) :
    (s ∣ 4*a^2*d+1 ∧ 4*a*d ∣ s+p) ↔
    ∃ e u : ℕ, 0 < e ∧ 0 < u ∧ s*e = 4*a^2*d+1 ∧ s+p = 4*a*d*u ∧
      ((s < S ∧ 4*d*a ∣ s+p) ∨ (e < E ∧ 4*d*a ∣ p*e+1) ∨
        (u < U ∧ s ∣ p^2+4*d*u^2)) := by
  constructor
  · rintro ⟨⟨e,he⟩,⟨u,hu⟩⟩
    have he' := he.symm
    have hp : 0 < e := Nat.pos_of_mul_pos_left (show 0 < s*e by omega)
    have hq : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 4*a*d*u by omega)
    refine ⟨e,u,hp,hq,he',hu,?_⟩
    by_cases ls : s < S
    · exact Or.inl ⟨ls,u,by linarith⟩
    right
    by_cases le : e < E
    · refine Or.inl ⟨le,?_⟩
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (4*d*a) a)).mpr
      exact ⟨u*e, by linarith only [he,congrArg (· * e) hu]⟩
    right
    constructor
    · by_contra! h
      apply (not_lt_of_ge hsize)
      calc
        4*d^2*S*E*U^2 ≤ 4*d^2*s*e*u^2 := by gcongr <;> omega
        _ < (4*d+1)*p^2 := fixedD_product ha hlt he' hu
    · apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right s (s+2*p))).mpr
      exact ⟨e*(4*d*u^2), by
        linarith only [congrArg (· ^ 2) hu,congrArg (· * (4*d*u^2)) he]⟩
  · rintro ⟨e,u,_,_,he,hu,_⟩
    exact ⟨⟨e,he.symm⟩,⟨u,hu⟩⟩

end ESC
