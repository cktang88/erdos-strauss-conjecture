module

public import ESC.Squarefree

@[expose] public section

/-!
# Exchanging divisors between the two linear branches

For a Type I factorization s v = a p + u, detect Type II at the same
pair (u,a) by intersecting two sets of divisor residues.
-/

namespace ESC.Linear

/-- The exchange works for any modulus dividing s+p, including a smaller
modulus obtained after extracting common factors from a and u. -/
theorem exchange_iff {m p s v : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hlt : s < p) (hm : m ∣ s+p) :
    (∃ y, y ∣ s*v ∧ m ∣ y+1) ↔
      ∃ t z, t ∣ s ∧ z ∣ v ∧ t ≡ p*z [MOD m] := by
  constructor
  · rintro ⟨y,hy,hy'⟩
    obtain ⟨b,z,⟨t,rfl⟩,hz,rfl⟩ := Nat.dvd_mul.mp hy
    refine ⟨t,z,dvd_mul_left _ _,hz,?_⟩
    apply Nat.ModEq.add_left_cancel' (b*t*z)
    have h₁ : m ∣ b*t*z+t := by
      rw [show b*t*z+t = (b*z+1)*t by ring]
      exact dvd_mul_of_dvd_left hy' _
    have h₂ : m ∣ b*t*z+p*z := by
      rw [← add_mul]
      exact dvd_mul_of_dvd_left hm _
    exact (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  · rintro ⟨t,z,ht,hz,he⟩
    have hc : m.Coprime t := by
      have hcp := Nat.coprime_of_lt_prime hs.ne' hlt hp
      exact ((Nat.coprime_self_add_right.mpr hcp.symm).symm.of_dvd_left hm).of_dvd_right ht
    obtain ⟨b,rfl⟩ := ht
    refine ⟨b*z,mul_dvd_mul (dvd_mul_left _ _) hz,hc.dvd_of_dvd_mul_right ?_⟩
    rw [show (b*z+1)*t = t*b*z+t by ring]
    apply Nat.modEq_zero_iff_dvd.mp
    apply (he.add_left (t*b*z)).trans
    rw [← add_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm _)

/-- A Type II divisor at any positive pair is detected by the two short rows. -/
theorem quick_of_divisor {M u a y : ℕ} (hp : (4*M+1).Prime) (hm : M % 3 = 0)
    (hu : 0 < u) (ha : 0 < a) (hy : y ∣ a*(4*M+1)+u) (hd : 4*u*a ∣ y+1) :
    QuickII M := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨v,hv⟩ := hy
  exact quick_of_linear hp hm hu ha hv hd

theorem separated {p u a s v : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) (hu : 0 < u) (ha : 0 < a)
    (hs : 0 < s) (hlt : s < p) (hv : s*v = a*p+u) (hd : 4*u*a ∣ s+p)
    {t z : ℕ} (ht : t ∣ s) (hz : z ∣ v) :
    ¬ t ≡ p*z [MOD 4*u*a] := by
  intro he
  obtain ⟨y,hy,hy'⟩ := (exchange_iff hp hs hlt hd).mpr ⟨t,z,ht,hz,he⟩
  have h := hr.1.1
  simp [Mordell] at h
  have heq : 4*(p/4)+1 = p := by omega
  rw [hv, ← heq] at hy
  exact hn (quick_of_divisor (by rwa [heq]) (by omega) hu ha hy hy')

/-- An equivalent local target under Type II failure. The reduced pair
is coprime and its product cannot divide the quarter index. -/
theorem reduced_iff {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) :
    SquarefreeHit p ↔ ∃ u a s v : ℕ, 0 < u ∧ 0 < a ∧ u.Coprime a ∧
      15 ≤ s ∧ s < p ∧ s*v = a*p+u ∧ 4*u*a ∣ s+p ∧ ¬ u*a ∣ p/4 ∧
      ∀ t z, t ∣ s → z ∣ v → ¬ t ≡ p*z [MOD 4*u*a] := by
  have h4 : p % 4 = 1 := by have := hr.mod_eight; omega
  constructor
  · rintro ⟨d,A,s,_,_,_,hA,_,hs,hlt,hsd,U,hU⟩
    have hU' : 0 < U := Nat.pos_of_mul_pos_left (show 0 < 4*A*d*U by omega)
    let g := U.gcd A
    let u := U/g
    let a := A/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hU'
    have eu : g*u = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U A)
    have ea : g*a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_right U A)
    have hu := Nat.pos_of_mul_pos_left (show 0 < g*u by omega)
    have ha := Nat.pos_of_mul_pos_left (show 0 < g*a by omega)
    have hd : 4*u*a ∣ s+p := ⟨g^2*d, by rw [hU,← eu,← ea]; ring⟩
    have hv : s ∣ a*p+u := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left s a)).mpr
      rw [show a*s+(a*p+u) = u*(4*A^2*d+1) by
        rw [← add_assoc,← mul_add,hU,← eu,← ea]
        ring]
      exact dvd_mul_of_dvd_right hsd _
    obtain ⟨v,hv⟩ := hv
    have H (t z : ℕ) (ht : t ∣ s) (hz : z ∣ v) :=
      separated hp hr hn hu ha (by omega : 0 < s) hlt hv.symm hd ht hz
    refine ⟨u,a,s,v,hu,ha,Nat.coprime_div_gcd_div_gcd hg,hs,hlt,hv.symm,hd,?_,H⟩
    rintro ⟨k,hk⟩
    apply H 1 1 (one_dvd _) (one_dvd _)
    rw [mul_one,show p = 4*u*a*k+1 by
      have e : p = 4*(p/4)+1 := by omega
      conv_lhs => rw [e,hk]
      ring]
    simpa only [zero_add] using (Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_mul_right (4*u*a) k))).symm
  · rintro ⟨u,a,s,v,hu,ha,_,hs,hlt,hv,⟨d,hd⟩,_⟩
    have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
    have hb : 2*u*a < p := by
      have := Nat.le_mul_of_pos_right (4*u*a) hd'
      linarith
    exact (tighten_typeI hp h4 hu ha (by omega) hlt hb hv.symm hd).squarefree hp hr

/-- An exchange with both factors nontrivial. -/
theorem exchange_2521 :
    23*329 = 3*2521+4 ∧ 48 ∣ 23+2521 ∧
    (23 : ℕ) ≡ 2521*47 [MOD 48] ∧ 47 ∣ 329 ∧ 48 ∣ 47+1 := by decide

/-- An isolated Type I pair even though the same prime admits Type II at (6,1). -/
theorem isolated_1201 :
    23*53 = 1*1201+18 ∧ 72 ∣ 23+1201 ∧
    71 ∣ 1*1201+6 ∧ 24 ∣ 71+1 ∧
    ¬ ∃ t z : ℕ, t ∣ 23 ∧ z ∣ 53 ∧ t ≡ 1201*z [MOD 72] := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  rintro ⟨t,z,ht,hz,h⟩
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 23)).mp ht with rfl|rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 53)).mp hz with rfl|rfl <;>
    revert h <;> decide

end ESC.Linear
