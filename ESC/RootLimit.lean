module

public import ESC.ElevenRescue
public import ESC.NormEleven

@[expose] public section

/-! How far can a single dual modulus cover both roots of a norm? -/
namespace ESC.RootLimit

variable {p c m ℓ h r s g H a b : ℕ}

private theorem decompose (hh : 0 < h) (hr : r ∣ h^2) (hs : s ∣ h^2) :
    ∃ g H a b, 0 < g ∧ 0 < H ∧ 0 < a ∧ a ≤ b ∧ h^2=g*H*a*b ∧
      ((r=a*g ∧ s=b*g) ∨ (r=b*g ∧ s=a*g)) := by
  have hr' := Nat.pos_of_dvd_of_pos hr (by positivity)
  have hs' := Nat.pos_of_dvd_of_pos hs (by positivity)
  obtain ⟨g,a,b,hg,hc,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left s hr')
  obtain ⟨T,ht⟩ := (Nat.dvd_mul_left g a).trans hr
  rw [ht,mul_comm g T] at hr hs
  obtain ⟨H,rfl⟩ := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_right hg hr) (Nat.dvd_of_mul_dvd_mul_right hg hs)
  have hH : 0 < H := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (show 0 < g*(a*b*H) by rw [← ht];positivity))
  rcases le_total a b with hab|hab
  · exact ⟨g,H,a,b,hg,hH,Nat.pos_of_mul_pos_right hr',hab,by rw [ht];ring,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨g,H,b,a,hg,hH,Nat.pos_of_mul_pos_right hs',hab,by rw [ht];ring,Or.inr ⟨rfl,rfl⟩⟩

private theorem small (hl : 0 < ℓ) (he : 4*h=m*ℓ+1) (hh : h^2=g*H*a*b)
    (hℓ : ℓ ≤ 2*b) (hg : g ≡ c*H [MOD ℓ]) (hne : g ≠ c*H) :
    ∃ e, 2*e ≤ c*(m+1)^2 ∧ e ≡ 4*(a*g) [MOD ℓ] ∧
      (e = 4*(a*g) ∨ e = 4*(a*(c*H))) := by
  have hu : 16*(g*H*a*b) ≤ (m+1)^2*ℓ^2 := by
    rw [← hh,← mul_pow]
    calc
      _ = (4*h)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by rw [he,add_mul];omega) 2
  have hm : 16*c*(g*H*a*b) ≤ c*(m+1)^2*ℓ^2 := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left c hu
  rcases lt_or_ge g ℓ with h|h
  · have h' : ℓ ≤ c*H := le_of_not_gt fun h' => hne (hg.eq_of_lt_of_lt h h')
    refine ⟨4*(a*g),?_,Nat.ModEq.refl _,Or.inl rfl⟩
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hl 2)
    calc
      _ ≤ 2*(4*(a*g))*(c*H*(2*b)) := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul h' hℓ)
      _ = 16*c*(g*H*a*b) := by ring
      _ ≤ _ := hm
  · refine ⟨4*(a*(c*H)),?_,(hg.symm.mul_left a).mul_left 4,Or.inr rfl⟩
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hl 2)
    calc
      _ ≤ 2*(4*(a*(c*H)))*(g*(2*b)) := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul h hℓ)
      _ = 16*c*(g*H*a*b) := by ring
      _ ≤ _ := hm

private theorem mod_one (he : 4*h=m*ℓ+1) : 16*h^2 ≡ 1 [MOD ℓ] := by
  have he' : 4*h ≡ 1 [MOD ℓ] := by rw [he]; simp [Nat.ModEq]
  convert he'.pow 2 using 1; ring

/-- A two-root certificate with cofactor m has either rs=c*h², or
a representative of one of its roots bounded solely in terms of m and c. -/
theorem alternative (hl : ℓ.Prime) (he : 4*h=m*ℓ+1)
    (hr : r ∣ h^2) (hs : s ∣ h^2)
    (ha : ℓ ∣ r+s) (hb : 16*r*s ≡ c [MOD ℓ]) :
    r*s=c*h^2 ∨ ∃ e, 2*e ≤ c*(m+1)^2 ∧ ℓ ∣ e^2+c ∧
      ∃ i, i ∣ h^2 ∧ (e=4*i ∨ e=4*c*i) := by
  obtain ⟨g,H,a,b,hg,hH,ha',hab,hd,ho⟩ := decompose (by omega) hr hs
  have hprod : r*s = g^2*a*b := by rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have hsum : r+s = (a+b)*g := by rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have hm := mod_one he
  have hcop : ℓ.Coprime g := by
    apply hl.coprime_iff_not_dvd.mpr
    intro hx
    have hz : 16*h^2 ≡ 0 [MOD ℓ] := by
      rw [hd]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _) _) _)
    exact hl.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hz))
  rw [hsum] at ha
  have hbound := Nat.le_of_dvd (by omega : 0 < a+b) (hcop.dvd_of_dvd_mul_right ha)
  have hcon : g ≡ c*H [MOD ℓ] := calc
    g = 1*g := by simp
    _ ≡ 16*h^2*g [MOD ℓ] := hm.symm.mul_right g
    _ = 16*r*s*H := by rw [hd,mul_assoc 16 r s,hprod]; ring
    _ ≡ c*H [MOD ℓ] := hb.mul_right H
  by_cases h : g=c*H
  · left
    rw [hprod,hd,h]
    ring
  right
  obtain ⟨e,hle,hx,hor⟩ := small hl.pos he hd (by omega) hcon h
  refine ⟨e,hle,Nat.modEq_zero_iff_dvd.mp ?_,?_⟩
  case refine_2 =>
    rcases hor with rfl|rfl
    · exact ⟨a*g,⟨H*b,by rw [hd];ring⟩,Or.inl rfl⟩
    · exact ⟨a*H,⟨g*b,by rw [hd];ring⟩,Or.inr (by ring)⟩
  have hdv := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ha (16*a*g))
  calc
    e^2+c ≡ (4*(a*g))^2+16*r*s [MOD ℓ] := (hx.pow 2).add hb.symm
    _ = (a+b)*g*(16*a*g) := by rw [mul_assoc 16 r s,hprod];ring
    _ ≡ 0 [MOD ℓ] := hdv

theorem bound (hl : ℓ.Prime) (he : 4*h=m*ℓ+1)
    (hr : r ∣ h^2) (hs : s ∣ h^2)
    (ha : ℓ ∣ r+s) (hb : 16*r*s ≡ 44 [MOD ℓ])
    (h₁ : m ∣ p+4*r) (h₂ : m ∣ p+4*s) (hbad : ¬ p^2 ≡ 44 [MOD m]) :
    ℓ ≤ (22*(m+1)^2)^2+44 := by
  rcases alternative hl he hr hs ha hb with heq'|⟨e,hb',hd,_⟩
  · exfalso
    apply hbad
    have h₃ : p^2 + 4*r*p ≡ 16*r*s + 4*r*p [MOD m] := by
      have heq := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h₁ p)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h₂ (4*r))).symm
      convert heq using 1 <;> ring
    have hm := mod_one (show 4*h=ℓ*m+1 by rw [mul_comm ℓ m];exact he)
    calc
      p^2 ≡ 16*r*s [MOD m] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h₃
      _ = 44*(16*h^2) := by rw [mul_assoc,heq'];ring
      _ ≡ 44*1 [MOD m] := hm.mul_left 44
      _ = 44 := by simp
  · exact le_trans (Nat.le_of_dvd (by positivity) hd)
      (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) _)

/-- For every cofactor dividing 165 the exceptional product is
impossible, even without imposing the two congruences modulo m. -/
theorem finite (hp : p.Prime) (hp4 : p%4=1) (hp' : 44 < p) (hl : ℓ.Prime)
    (hn : ℓ ∣ p^2+44) (hm : m ∣ 165) (he : 4*h=m*ℓ+1)
    (hr : r ∣ h^2) (hs : s ∣ h^2)
    (ha : ℓ ∣ r+s) (hb : 16*r*s ≡ 44 [MOD ℓ]) :
    ∃ e, e ≤ 22*(m+1)^2 ∧ ℓ ∣ e^2+44 ∧
      ∃ i, i ∣ h^2 ∧ (e=4*i ∨ e=176*i) := by
  rcases alternative hl he hr hs ha hb with hx|⟨e,he',hd,hi⟩
  · have hd : 44 ∣ h^2 := by
      have hsp := Nat.pos_of_dvd_of_pos hs (pow_pos (show 0 < h by omega) 2)
      obtain ⟨b,hb'⟩ := hs
      have hq : r = 44*b := by
        apply Nat.eq_of_mul_eq_mul_right hsp
        rw [hx,hb']
        ring
      exact (show 44 ∣ r from ⟨b,hq⟩).trans hr
    have hj : 11 ∣ h := (show Nat.Prime 11 by decide).dvd_of_dvd_pow
      (dvd_trans (by decide : 11 ∣ 44) hd)
    have ht := NormEleven.residues hp hp4 hp' hn
    have ho : m=1 ∨ m=3 ∨ m=5 ∨ m=11 ∨ m=15 ∨ m=33 ∨ m=55 ∨ m=165 := by
      have : ∀ i : Fin 166, (i:ℕ) ∣ 165 →
          i.val=1 ∨ i.val=3 ∨ i.val=5 ∨ i.val=11 ∨ i.val=15 ∨
          i.val=33 ∨ i.val=55 ∨ i.val=165 := by decide +kernel
      exact this ⟨m, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩ hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · exact ⟨e,by omega,hd,hi⟩

end ESC.RootLimit
