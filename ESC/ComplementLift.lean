module

public import ESC.Inverse

@[expose] public section

/-! Test the complementary divisor of a lifted inverse witness. -/

namespace ESC.Inverse

variable {p g r t c z d : ℕ}

/-- Test d = g/a in one residue class, with no need to factor g. -/
def Complement (g c z : ℕ) : Prop :=
  ∃ d, 11 ≤ d ∧ d ≤ g / (c+z) ∧ d ∣ g ∧ z ∣ d+4*g^2

/-- Passing to the complementary divisor preserves the exact lift condition. -/
theorem complement_iff (hg : 0 < g) (hz : 0 < z) (hf : z ∣ 4*g*c+1) :
    Complement g c z ↔
      ∃ a k, 0 < k ∧ a ∣ g ∧ 11*a ≤ g ∧ a = c+k*z := by
  constructor
  · rintro ⟨d,hd,hd',⟨a,he⟩,hm⟩
    have hdpos : 0 < d := by omega
    have hb := (Nat.le_div_iff_mul_le (by omega : 0 < c+z)).mp hd'
    rw [he] at hb
    have hca := Nat.le_of_mul_le_mul_left hb hdpos
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show c ≤ a by omega)
    have hcop : z.Coprime d := by
      have h : (4*g*c+1).Coprime (4*g*c) :=
        Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      exact (h.of_dvd_left hf).of_dvd_right ⟨4*a*c,by rw [he];ring⟩
    have hm' : z ∣ 4*g*a+1 := by
      apply hcop.dvd_of_dvd_mul_left
      rwa [show d*(4*g*a+1) = d+4*g^2 by rw [he];ring]
    have hzb : z ∣ b := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hm' c)).mpr
      rw [show c*(4*g*a+1)+b = a*(4*g*c+1) by rw [hb];ring]
      exact dvd_mul_of_dvd_right hf _
    obtain ⟨k,hk⟩ := hzb
    refine ⟨a,k,Nat.pos_of_mul_pos_left (show 0 < z*k by omega),⟨d,by rw [he,mul_comm]⟩,
      (Nat.mul_le_mul_right a hd).trans_eq he.symm,?_⟩
    rw [hb,hk,mul_comm z]
  · rintro ⟨a,k,hk,⟨d,he⟩,ha,ha'⟩
    have hap : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*d by omega)
    have hd := Nat.le_of_mul_le_mul_right (show 11*a ≤ d*a by rwa [mul_comm d,← he]) hap
    have hca : c+z ≤ a := by
      rw [ha']
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hk) _
    refine ⟨d,hd,(Nat.le_div_iff_mul_le (by omega : 0 < c+z)).mpr ?_,⟨a,by rw [he,mul_comm]⟩,?_⟩
    · exact (Nat.mul_le_mul_left d hca).trans_eq (by rw [he,mul_comm])
    · rw [show d+4*g^2 = d*(4*g*c+1)+4*g*d*k*z by rw [he,ha'];ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_right hf _) (Nat.dvd_mul_left _ _)

/-- The same two complementary tests replace the lifted branch of Hit. -/
theorem hit_iff_complement :
    Hit p ↔ ∃ g r t c, 0 < g ∧ 2*g < p ∧ Data p g r t c ∧
      (c ∣ g ∨ Complement g c r ∨ Complement g c t) := by
  have eq {g r t c : ℕ} (hg : 0 < g) (hf : Data p g r t c) :
      (22*c < g ∧ ∃ a k, 0 < k ∧ a ∣ g ∧ 11*a ≤ g ∧
          (a = c+k*r ∨ a = c+k*t)) ↔ Complement g c r ∨ Complement g c t := by
    have hcrt := quotient_lt hf
    obtain ⟨hr,_,ht,_,he,_⟩ := hf
    rw [complement_iff hg hr ⟨t,he.symm⟩,complement_iff hg ht ⟨r,by rw [← he,mul_comm]⟩]
    constructor
    · rintro ⟨_,a,k,hk,ha,hb,h|h⟩
      · exact .inl ⟨a,k,hk,ha,hb,h⟩
      · exact .inr ⟨a,k,hk,ha,hb,h⟩
    · rintro (⟨a,k,hk,ha,hb,h⟩|⟨a,k,hk,ha,hb,h⟩)
      · have := Nat.le_mul_of_pos_left r hk
        exact ⟨by omega,a,k,hk,ha,hb,.inl h⟩
      · have := Nat.le_mul_of_pos_left t hk
        exact ⟨by omega,a,k,hk,ha,hb,.inr h⟩
  constructor
  · rintro ⟨g,r,t,c,hg,hb,hf,h⟩
    exact ⟨g,r,t,c,hg,hb,hf,h.imp_right (eq hg hf).mp⟩
  · rintro ⟨g,r,t,c,hg,hb,hf,h⟩
    exact ⟨g,r,t,c,hg,hb,hf,h.imp_right (eq hg hf).mpr⟩

/-- Once z reaches the square root of g, even before testing divisibility
there is at most one candidate in the indicated interval. -/
theorem complement_unique {d' : ℕ} (hz : 0 < z) (h : g ≤ z^2)
    (hd : 11 ≤ d) (hb : d ≤ g/(c+z)) (hm : z ∣ d+4*g^2)
    (hd' : 11 ≤ d') (hb' : d' ≤ g/(c+z)) (hm' : z ∣ d'+4*g^2) : d = d' := by
  have bound (a : ℕ) (ha : a ≤ g/(c+z)) : a ≤ z := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [← sq]
    exact (Nat.mul_le_mul_left a (show z ≤ c+z by omega)).trans
      (((Nat.le_div_iff_mul_le (by omega : 0 < c+z)).mp ha).trans h)
  have h1 := bound _ hb
  have h2 := bound _ hb'
  have hmod : d-1 ≡ d'-1 [MOD z] := by
    apply Nat.ModEq.add_right_cancel' (1+4*g^2)
    rw [show d-1+(1+4*g^2) = d+4*g^2 by omega, show d'-1+(1+4*g^2) = d'+4*g^2 by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hm').symm
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt (by omega : d-1 < z),Nat.mod_eq_of_lt (by omega : d'-1 < z)] at hmod
  omega

end ESC.Inverse
