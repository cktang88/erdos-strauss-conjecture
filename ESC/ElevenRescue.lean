module

public import ESC.Remaining

@[expose] public section

/-! A prime label in a norm can activate either of two dual witnesses.
The dual modulus is allowed to be composite and its index may be large.
The transfer theorem supplies an index within the checked cutoff. -/

namespace ESC.ElevenRescue

variable {p n m ℓ h r s : ℕ}

/-- In particular h = 5,6 divide M = (p-1)/4 when p ≡ 1 mod 120.
At these two indices the same fixed test includes every dual witness. -/
theorem fixed_same {M : ℕ} (hh : 0 < h) (hd : h ∣ M)
    (hw : Transfer.DualAt M h r) : Transfer.FixedAt M h r := by
  refine ⟨hw.1.trans (pow_dvd_pow_of_dvd (Nat.dvd_add hd (dvd_refl h)) 2), ?_⟩
  obtain ⟨j,c⟩ := (Transfer.dual_iff_cert hh).mp hw
  refine ⟨j, ?_⟩
  linarith only [c.balance, congrArg (· * j) (show 4*h-1+1 = 4*h by omega)]

private theorem of_dual (hp : p.Prime) (hc : p%12 = 1)
    (hh : 0 < h) (hr : r ∣ h^2) (hd : 4*h-1 ∣ p+4*r) : QuickII (p/4) := by
  have he : 4*(p/4)+1 = p := by omega
  have hp' : (4*(p/4)+1).Prime := by rwa [he]
  have hhit : Transfer.DualAt (p/4) h r := ⟨hr, by rwa [he]⟩
  obtain ⟨j,hj,hb,hf,_⟩ := Transfer.dual_to_fixed hh hhit
  exact (Transfer.residual_shortII_iff hp' (by omega)).mp
    ((Transfer.fixed_iff_shortII hp').mp ⟨j,_,hj,hb,hf⟩)

/-- For any norm divisor and reciprocal offset t, the fixed offset
is congruent to -n*t modulo the divisor, with no primality conditions. -/
theorem marks {x t : ℕ} (hn : ℓ ∣ p^2+n) (hk : ℓ ∣ p*t+1) :
    ℓ ∣ p+x ↔ ℓ ∣ x+n*t := by
  have e : p+x+(p^2+n)*t = x+n*t + p*(p*t+1) := by ring
  have h₁ : ℓ ∣ (p^2+n)*t := dvd_mul_of_dvd_left hn _
  have h₂ : ℓ ∣ p*(p*t+1) := dvd_mul_of_dvd_right hk _
  rw [← Nat.dvd_add_left h₁, e, Nat.dvd_add_left h₂]

/-- Use a retained reciprocal mark to test a composite dual modulus. -/
theorem lift_mark {t : ℕ} (hp : p.Prime) (hc : p%12 = 1)
    (hn : ℓ ∣ p^2+n) (hk : ℓ ∣ p*t+1) (hm : m.Coprime ℓ)
    (hh : 0 < h) (he : 4*h-1 = m*ℓ) (hr : r ∣ h^2)
    (ha : m ∣ p+4*r) (hb : ℓ ∣ 4*r+n*t) : QuickII (p/4) :=
  of_dual hp hc hh hr (he ▸ hm.mul_dvd_of_dvd_of_dvd ha ((marks hn hk).mpr hb))

/-- The roots modulo ℓ of the norm give opposite dual residues.
A compatible second modulus m lifts both residues to the same index h. -/
theorem two_roots (hp : p.Prime) (hc : p%12 = 1)
    (hl : ℓ.Prime) (hn : ℓ ∣ p^2+n) (hm : m.Coprime ℓ)
    (hh : 0 < h) (he : 4*h-1 = m*ℓ) (hr : r ∣ h^2) (hs : s ∣ h^2)
    (ha : ℓ ∣ r+s) (hb : 16*r*s ≡ n [MOD ℓ])
    (h₁ : m ∣ p+4*r) (h₂ : m ∣ p+4*s) : QuickII (p/4) := by
  have hz : 4*p*(r+s) ≡ 0 [MOD ℓ] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ha _)
  have hd : ℓ ∣ (p+4*r)*(p+4*s) := by
    rw [show (p+4*r)*(p+4*s) = p^2 + (4*p*(r+s)+16*r*s) by ring]
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((hz.add hb).add_left _).trans (by
      rw [zero_add]
      exact Nat.modEq_zero_iff_dvd.mpr hn)
  rcases hl.dvd_mul.mp hd with h'|h'
  · exact of_dual hp hc hh hr (he ▸ hm.mul_dvd_of_dvd_of_dvd h₁ h')
  · exact of_dual hp hc hh hs (he ▸ hm.mul_dvd_of_dvd_of_dvd h₂ h')

/-- Although 89 is 1 modulo 44, its occurrence rules out failure at target 27. -/
theorem neutral89 (hp : p.Prime) (hc : p%12 = 1) (h5 : p%5 = 1)
    (h11 : p%11 = 6) (hn : 89 ∣ p^2+44) : QuickII (p/4) :=
  two_roots (m:=55) (h:=1224) (r:=81) (s:=93636) hp hc
    (by norm_num) hn (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)

/-- The actual prime 37 in the list (3,37) with p ≡ 2 mod 7. -/
theorem label37 (hp : p.Prime) (hc : p%12 = 1) (h5 : p%5 = 1)
    (h7 : p%7 = 2) (hn : 37 ∣ p^2+44) : QuickII (p/4) :=
  two_roots (m:=35) (h:=324) (r:=486) (s:=17496) hp hc
    (by norm_num) hn (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)

/-- One of the two roots at the 3-class label 47. -/
theorem label47 (hp : p.Prime) (hc : p%12 = 1) (h47 : p%47 = 35) :
    QuickII (p/4) :=
  of_dual (h:=12) (r:=3) hp hc (by decide) (by decide) (by omega)

/-- The 23-class label 683, for the root p ≡ 582 mod 683. -/
theorem label683 (hp : p.Prime) (hc : p%12 = 1) (h5 : p%5 = 1)
    (h683 : p%683 = 582) : QuickII (p/4) :=
  of_dual (h:=854) (r:=196) hp hc (by decide) (by decide) (by omega)

/-- At the actual prime 23 a third copy of 3 in (p+23)/4 is enough
for the root p ≡ 5 mod 23. The fixed divisor is 729. -/
theorem label23 (hp : p.Prime) (hc : p%12 = 1) (h23 : p%23 = 5)
    (h27 : p%27 = 4) : QuickII (p/4) := by
  have he : 4*(p/4)+1 = p := by omega
  have hp' : (4*(p/4)+1).Prime := by rwa [he]
  have hf : Transfer.FixedAt (p/4) 6 729 := by
    refine ⟨?_, by omega⟩
    exact pow_dvd_pow_of_dvd (by omega : 27 ∣ p/4+6) 2
  exact (Transfer.residual_shortII_iff hp' (by omega)).mp
    ((Transfer.fixed_iff_shortII hp').mp ⟨6,729,by decide,by omega,hf⟩)

end ESC.ElevenRescue
