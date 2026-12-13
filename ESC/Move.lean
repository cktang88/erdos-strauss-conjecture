module

public import ESC.Exchange

@[expose] public section

/-! A unit defect can require a quadratic increase in the auxiliary input
even when arbitrary new factors are allowed alongside the shared prime. -/

namespace ESC.Move

open Exchange

variable {p q z w u v L A : ℕ}

/-- Every success retaining q on the n=D=1 row has two prescribed residues. -/
theorem residues (hq : q = 15*z+7) (hp : q.Prime) (hw : q ∣ w+(5*z+3))
    (hr : Route p L A 1 1 w u v) (hd : q ∣ L) :
    u ≡ 5*z+3 [MOD q] ∧ v ≡ 12*z+6 [MOD q] := by
  have hu : u ≡ 5*z+3 [MOD q] := Nat.ModEq.add_left_cancel' w
    ((Nat.modEq_zero_iff_dvd.mpr (hd.trans hr.mark)).trans (Nat.modEq_zero_iff_dvd.mpr hw).symm)
  have he : 4*u*v = L*A+u+v := by simpa using hr.row
  have hc : q.Coprime (20*z+11) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    have := Nat.le_of_dvd (show 0 < 20*z+11-q by omega) (Nat.dvd_sub he (dvd_refl q))
    omega
  have hv : (20*z+11)*v ≡ 5*z+3 [MOD q] := by
    apply Nat.ModEq.add_right_cancel' v
    rw [show (20*z+11)*v+v = 4*(5*z+3)*v by ring]
    apply ((hu.symm.mul_left 4).mul_right v).trans
    rw [he]
    have h0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd A)
    simpa using (h0.add hu).add_right v
  refine ⟨hu,Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (hv.trans ?_)⟩
  rw [show (20*z+11)*(12*z+6) = 5*z+3 + q*(16*z+9) by rw [hq];ring]
  simp

private theorem lower {x y : ℕ} (h : x ≡ y [MOD q]) (hy : y < q) :
    x = y ∨ y+q ≤ x := by
  have e := Nat.mod_add_div x q
  rw [show x%q=y from Eq.trans h (Nat.mod_eq_of_lt hy)] at e
  by_cases hz : x/q=0
  · simp [hz] at e
    exact .inl e.symm
  · have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hz)
    omega

/-- At u₀=5z+3 the proposed input q misses by exactly one.
Any other offset retaining q uses an input at least q(112z+55). -/
theorem cost (hq : q = 15*z+7) (hp : q.Prime) (hw : q ∣ w+(5*z+3))
    (he : 2 ∣ w) (hr : Route p L A 1 1 w u v) (hd : q ∣ L) :
    q*(16*z+9) ≤ L*A ∧ (u ≠ 5*z+3 → q*(112*z+55) ≤ L*A) := by
  obtain ⟨hu,hv⟩ := residues hq hp hw hr hd
  have hu' := lower hu (by omega)
  have hv' := lower hv (by omega)
  have hl : 5*z+3 ≤ u := by omega
  have hk : 12*z+6 ≤ v := by omega
  have e : 4*u*v = L*A+u+v := by simpa using hr.row
  have odd : ¬ 2 ∣ L*A := by
    intro h
    have hc := hr.reduced.mul_left (hr.reduced.of_dvd_left hr.factor)
    have := Nat.dvd_gcd h he
    rw [hc.gcd_eq_one] at this
    omega
  rw [hq]
  constructor
  · nlinarith [Nat.mul_le_mul_left u hk]
  intro h
  rcases hv' with eq|gt
  · have huu : 5*z+3+2*q ≤ u := by
      have hdiv : q ∣ u-(5*z+3) := (Nat.modEq_iff_dvd' hl).mp hu.symm
      obtain ⟨n,hn⟩ := hdiv
      have hodd : ¬ 2 ∣ u := by
        intro h
        apply odd
        rw [eq, mul_assoc] at e
        omega
      rcases n with _|_|n
      · rw [mul_zero] at hn;omega
      · simp only [zero_add,mul_one] at hn;omega
      · have := Nat.mul_le_mul_left q (show 2 ≤ n+1+1 by omega)
        omega
    nlinarith [Nat.mul_le_mul_left u hk]
  · have huu : 5*z+3+q ≤ u := by omega
    nlinarith [Nat.mul_le_mul_left u gt]

/-- Check a factor at a different offset. With the second divisibility,
a defect-one attempt at the first offset gives an optimal changed route. -/
theorem change (hq : q = 15*z+7) (hp : p = 1+4*w)
    (hw : q ∣ w+(5*z+3)) (hf : (112*z+55) ∣ w+(35*z+17))
    (hcop : q.Coprime (112*z+55)) (hc : (q*(112*z+55)).Coprime w)
    (hs : 35*z+17 ≤ w) :
    Route p (q*(112*z+55)) 1 1 1 w (35*z+17) (12*z+6) ∧ Sol p := by
  have hin : Route p (q*(112*z+55)) 1 1 1 w (35*z+17) (12*z+6) := by
    have hq0 : 0 < q := by omega
    refine ⟨by positivity, by decide, one_dvd _, by decide, by decide,
      by omega, by omega, by simpa using hp, hc, ?_, ?_, ?_⟩
    · rw [hq];ring
    · apply hcop.mul_dvd_of_dvd_of_dvd _ hf
      rw [show w+(35*z+17) = (w+(5*z+3))+2*q by omega]
      exact Nat.dvd_add hw (Nat.dvd_mul_left ..)
    · omega
  exact ⟨hin,hin.solve⟩

end ESC.Move
