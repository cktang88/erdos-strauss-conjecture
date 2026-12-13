module

public import ESC.OpenAITransfer

@[expose] public section

/-! An effective abc input forces a prime outside a prescribed support on one
of two affine forms. The coefficients and determinant need not be coprime.
See research/Heights.md for the specialization to both families of rows. -/

namespace ESC.Heights

open OpenAITransfer

/-- The inequality of OpenAI family 383, specialized to one epsilon and
one candidate multiplier. The multiplier can be taken from EffectiveABC. -/
def Bound (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → a.Coprime b →
    (c : ℝ) ≤ C * (rad (a*b*c) : ℝ)^(1+ε)

private lemma support {U V D N a b c : ℕ} (hd : 0 < D) (hn : 0 < N)
    (ha : a ∣ U) (hb : b ∣ D) (hc : c ∣ V)
    (hs : ∀ r : ℕ, r.Prime → r ∣ U*V → r ∣ N) :
    rad (a*b*c) ≤ D*N := by
  apply Nat.le_of_dvd (by positivity)
  apply dvd_trans _ (show (D*N).primeFactors.prod id ∣ D*N from
    Nat.prod_primeFactors_dvd _)
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  obtain ⟨hp,hr,_⟩ := Nat.mem_primeFactors.mp hr
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,by positivity⟩
  rcases hp.dvd_mul.mp hr with hab|hc'
  · rcases hp.dvd_mul.mp hab with ha'|hb'
    · exact dvd_mul_of_dvd_right (hs r hp (dvd_mul_of_dvd_left (ha'.trans ha) _)) _
    · exact dvd_mul_of_dvd_left (hb'.trans hb) _
  · exact dvd_mul_of_dvd_right (hs r hp (dvd_mul_of_dvd_right (hc'.trans hc) _)) _

/-- Every prescribed support N misses a prime on at least one row
above the stated threshold. U and V may be scaled by row coefficients. -/
theorem escape {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) (abc : Bound ε C)
    {U V D N : ℕ} (hu : 0 < U) (hd : 0 < D) (hn : 0 < N) (eq : U+D=V)
    (hbig : (D : ℝ)*C*((D*N:ℕ):ℝ)^(1+ε) < (V:ℝ)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ U*V ∧ ¬ r ∣ N := by
  by_contra! hs
  let g := U.gcd D
  let a := U/g
  let b := D/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have ea : g*a = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U D)
  have eb : g*b = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right U D)
  have ec : g*(a+b) = V := by rw [mul_add,ea,eb,eq]
  have ha : 0 < a := Nat.pos_of_mul_pos_left (ea.symm ▸ hu : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (eb.symm ▸ hd : 0 < g*b)
  have hr := support hd hn (show a ∣ U from ⟨g,by rw [mul_comm,ea]⟩)
    (show b ∣ D from ⟨g,by rw [mul_comm,eb]⟩)
    (show a+b ∣ V from ⟨g,by rw [mul_comm,ec]⟩) hs
  have hgd : g ≤ D := Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)
  apply hbig.not_ge
  calc
    _ = (g:ℝ)*((a+b:ℕ):ℝ) := by rw [← Nat.cast_mul,ec]
    _ ≤ (g:ℝ)*(C*(rad (a*b*(a+b)):ℝ)^(1+ε)) :=
      mul_le_mul_of_nonneg_left (abc a b _ ha hb rfl (Nat.coprime_div_gcd_div_gcd hg))
        (by positivity)
    _ ≤ (D:ℝ)*(C*((D*N:ℕ):ℝ)^(1+ε)) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- Two distinct affine functions at the same input. Include the slopes
in the excluded support so that the resulting prime divides a row value. -/
theorem affine {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) (abc : Bound ε C)
    {p a b c d D S : ℕ} (hp : 0 < p) (ha : 0 < a) (hC : 0 < c)
    (hd : 0 < D) (hs : 0 < S) (det : c*b + D = a*d)
    (hbig : (D : ℝ)*C*((D*(a*c*S):ℕ):ℝ)^(1+ε) < (p:ℝ)) :
    ∃ r : ℕ, r.Prime ∧ (r ∣ a*p+b ∨ r ∣ c*p+d) ∧ ¬ r ∣ S := by
  have hmain : p ≤ a*(c*p+d) :=
    le_trans (le_trans (Nat.le_mul_of_pos_left p hC) (Nat.le_add_right _ _))
      (Nat.le_mul_of_pos_left _ ha)
  have h := escape he hc abc (U:=c*(a*p+b)) (V:=a*(c*p+d)) (by positivity) hd
    (show 0 < a*c*S by positivity) (by linarith only [det])
    (hbig.trans_le (by exact_mod_cast hmain))
  obtain ⟨r,hr,hdiv,havoid⟩ := h
  have ha' : ¬r ∣ a := fun h => havoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hc' : ¬r ∣ c := fun h => havoid (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  refine ⟨r,hr,?_,fun h => havoid (dvd_mul_of_dvd_right h _)⟩
  rcases hr.dvd_mul.mp hdiv with h|h
  · exact .inl ((hr.dvd_mul.mp h).resolve_left hc')
  · exact .inr ((hr.dvd_mul.mp h).resolve_left ha')

end ESC.Heights
