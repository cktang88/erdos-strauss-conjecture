module

public import ESC.FirstPair

@[expose] public section

/-!
# A forced exchange at the first product

The congruence used in the factorial progression supplies a second
divisibility. The original pair itself consequently yields Type II.
-/

namespace ESC.FirstPair

/-- If u+a divides the complementary factor, cancel it first. This
version allows s and u+a to have common factors. -/
theorem exchange_of_divisor {p u a s v : ℕ} (hp : 0 < p) (hu : 0 < u)
    (hv : a*p+u = s*v) (hd : 4*u*a ∣ s+p) (hb : 4*a*(u+a) ∣ p-1)
    (hc : s.Coprime (4*u*a)) (hdiv : u+a ∣ v) :
    ∃ z, v = (u+a)*z ∧ z ∣ a*p+u ∧ 4*u*a ∣ z+1 := by
  obtain ⟨z,rfl⟩ := hdiv
  refine ⟨z,rfl,⟨s*(u+a),by rw [hv]; ring⟩,?_⟩
  apply hc.symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < u+a by omega)
  have haux : (u+a)*(4*u*a) ∣ u*(p-1) := by
    rw [show (u+a)*(4*u*a) = u*(4*a*(u+a)) by ring]
    exact Nat.mul_dvd_mul_left _ hb
  apply (Nat.dvd_add_iff_left haux).mpr
  rw [show (u+a)*(s*(z+1))+u*(p-1) = (u+a)*(s+p) by
    linarith only [hv,congrArg (u * ·) (Nat.sub_add_cancel hp)]]
  exact Nat.mul_dvd_mul_left _ hd

/-- Coprimality with u+a forces the required divisibility of v.
Neither of the exchange lemmas requires primality of p. -/
theorem forced_exchange {p u a s : ℕ} (hp : 0 < p) (hu : 0 < u)
    (hs : s ∣ a*p+u) (hd : 4*u*a ∣ s+p)
    (hb : 4*a*(u+a) ∣ p-1) (hc : s.Coprime (4*u*a*(u+a))) :
    ∃ z, a*p+u = s*((u+a)*z) ∧ z ∣ a*p+u ∧ 4*u*a ∣ z+1 := by
  obtain ⟨v,hv⟩ := hs
  have hdiv : u+a ∣ v := by
    apply (hc.of_dvd_right (Nat.dvd_mul_left _ _)).symm.dvd_of_dvd_mul_left
    rw [← hv, show a*p+u = a*(p-1)+(u+a) by
      linarith only [congrArg (a * ·) (Nat.sub_add_cancel hp)]]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_trans (Nat.dvd_mul_left _ _) hb) _)
      (dvd_refl _)
  obtain ⟨z,rfl,hz,hm⟩ := exchange_of_divisor hp hu hv hd hb
    (hc.of_dvd_right (Nat.dvd_mul_right _ _)) hdiv
  exact ⟨z,hv,hz,hm⟩

/-- Every prime from the choice of H in first_product has a Type II hit
at (q,1). In particular this family never tests the QuickII failure case. -/
theorem progression_quick {p H q : ℕ} (hp : p.Prime) (hq : q.Prime) (hb : 7 < q)
    (hpos : 0 < H) (hH : 840*(q-1).factorial ∣ H) (hc : ¬ q ∣ H-1)
    (he : p ≡ 1 [MOD H]) (hs : H-1 ∣ p+q) (hd : 4*q ∣ H-1+p) :
    (∃ z, p+q = (H-1)*((q+1)*z) ∧ z ∣ p+q ∧ 4*q ∣ z+1) ∧ QuickII (p/4) := by
  have h840 : 840 ∣ H := dvd_trans (Nat.dvd_mul_right _ _) hH
  have h8 : p%840 = 1 := he.of_dvd h840
  have hplus : 4*(q+1) ∣ H := by
    obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
    rw [show 4*(q+1) = 8*(k+1) by omega]
    exact dvd_trans (Nat.mul_dvd_mul (by decide : 8 ∣ 840)
      (Nat.dvd_factorial (by omega) (by omega))) hH
  have hcop : (H-1).Coprime H := by
    conv_rhs => rw [show H = H-1+1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdiv := (Nat.modEq_iff_dvd' hp.pos).mp (he.of_dvd hplus).symm
  have hcop' : (H-1).Coprime (4*q*(q+1)) := by
    rw [show 4*q*(q+1) = 4*(q+1)*q by ring]
    exact (hcop.of_dvd_right hplus).mul_right (hq.coprime_iff_not_dvd.mpr hc).symm
  have h := forced_exchange (s := H-1) (a := 1) hp.pos hq.pos
    (by simpa using hs) (by simpa using hd) (by simpa using hdiv) (by simpa using hcop')
  simp only [one_mul,mul_one] at h
  refine ⟨h,?_⟩
  obtain ⟨z,_,hz,hm⟩ := h
  have eq : 4*(p/4)+1 = p := by omega
  exact Linear.quick_of_divisor (M := p/4) (y := z) (by rwa [eq]) (by omega)
    hq.pos (show 0 < 1 by decide) (by simpa [eq] using hz) (by simpa using hm)

/-- At a = 1 with u ≡ 3 modulo 4 the offset and the coefficient u can
trade places. In particular u = 11 would violate ThirdResidual. -/
theorem swap_offset {p u s : ℕ} (hp : p % 4 = 1) (hu : u % 4 = 3)
    (hs : s ∣ p+u) (hd : 4*u ∣ s+p) :
    u ∣ p+s ∧ 4*s ∣ u+p ∧ AtOffset p u := by
  have hs4 : 4 ∣ s+p := dvd_trans (Nat.dvd_mul_right _ _) hd
  have hcop : Nat.Coprime 4 s :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : s % 2 = 1))).pow_left 2
  have hpu : 4 ∣ p+u := by omega
  have hus : u ∣ p+s := by
    rw [add_comm]
    exact dvd_trans (Nat.dvd_mul_left _ _) hd
  refine ⟨hus, by rw [add_comm]; exact hcop.mul_dvd_of_dvd_of_dvd hpu hs, ?_⟩
  obtain ⟨x,hx⟩ := hpu
  have hsx : s ∣ x := hcop.symm.dvd_of_dvd_mul_left (hx ▸ hs)
  exact atOffset_of_pair (by omega) hx (Nat.dvd_mul_right _ _) (dvd_mul_of_dvd_right hsx _) hus

end ESC.FirstPair
