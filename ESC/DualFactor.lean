module

public import ESC.Transfer
public import ESC.Leaves
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-! A necessary size condition if a divisor of a reciprocal row
is itself a successful modulus of the dual Type II test. -/

namespace ESC.DualFactor

variable {t z h p r a b w k : ℕ}

theorem ratio (hh : 0 < h) (hr : r ∣ h^2) :
    ∃ a b w : ℕ, 0 < a ∧ 0 < b ∧ 0 < w ∧ h = w*a*b ∧ r*b = h*a := by
  rw [sq] at hr
  obtain ⟨u,v,hu,⟨s,hs⟩,rfl⟩ := Nat.dvd_mul.mp hr
  have hpos := Nat.pos_of_dvd_of_pos hu hh
  obtain ⟨g,a,b,_,hc,ha,hb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left s hpos)
  have had : a ∣ h := dvd_trans ⟨g,ha⟩ hu
  have hbd : b ∣ h := dvd_trans ⟨g,hb⟩ (show s ∣ h from ⟨v,hs.trans (mul_comm ..)⟩)
  obtain ⟨w,hw⟩ := hc.mul_dvd_of_dvd_of_dvd had hbd
  have hw' : h = w*a*b := hw.trans (by ring)
  refine ⟨a,b,w, Nat.pos_of_dvd_of_pos had hh, Nat.pos_of_dvd_of_pos hbd hh,
    Nat.pos_of_dvd_of_pos (show w ∣ h from ⟨a*b,hw.trans (mul_comm ..)⟩) hh,hw',?_⟩
  rw [hs,ha,hb];ring

theorem size (ht : 19 ≤ t) (ht4 : t%4 = 3)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hk : 0 < k)
    (hz : z+1 = 4*w*a*b) (he : t*a = b+z*k) :
    12*z ≤ (t-1)*(t-9) := by
  have h : t*a+k = b+(4*w*b*k)*a := by linarith only [he,congrArg (· * k) hz]
  rcases le_or_gt (4*w*b*k) t with hle|hlt
  · obtain ⟨e,ht'⟩ := Nat.exists_eq_add_of_le hle
    have h3 : 3 ≤ e := by rw [show t = 4*(w*b*k)+e by rw [ht'];ring] at ht4;omega
    have hb' : k+e*a = b := by linarith only [h,congrArg (· * a) ht']
    have h1 : 4*w*b ≤ t-3 := by have := Nat.le_mul_of_pos_right (4*w*b) hk;omega
    have h2 : 4*b ≤ 4*w*b := by
      exact Nat.mul_le_mul_right b (by omega)
    have h3' : 12*a ≤ t-7 := by
      have := Nat.mul_le_mul_right a h3
      omega
    have h4 := Nat.mul_le_mul h1 h3'
    have e1 : t-1+1=t := by omega
    have e3 : t-3+3=t := by omega
    have e7 : t-7+7=t := by omega
    have e9 : t-9+9=t := by omega
    nlinarith only [hz,h4,congrArg (· * (t-7)) e3,congrArg (· * (t-9)) e1,
      congrArg (t * ·) e7,congrArg (t * ·) e9,e7,e9]
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ 4*w*b*k from hlt)
  have hk' : k = b+(1+e)*a := by linarith only [h,congrArg (· * a) he']
  have ht' : t = 4*w*b^2 + z*(1+e) := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [he,hk']
    linarith only [congrArg (· * b) hz]
  have h4 : 4 ≤ 4*w*b^2 := by
    have := Nat.le_mul_of_pos_right (4*w) (by positivity : 0 < b^2)
    omega
  have hz' : z+4 ≤ t := by nlinarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 19+j-1 = 18+j by omega,show 19+j-9 = 10+j by omega]
  nlinarith

theorem cutoff (ht : 19 ≤ t) (ht4 : t%4 = 3)
    (hz : z+1 = 4*h) (hzK : z ∣ p*t+1) (hn : ¬ t ∣ z+1)
    (hr : r ∣ h^2) (hd : z ∣ p+4*r) :
    12*z ≤ (t-1)*(t-9) := by
  obtain ⟨a,b,w,ha,hb,hw,hh,he⟩ := ratio (by omega) hr
  have hz' : z+1 = 4*w*a*b := hz.trans (by rw [hh];ring)
  have hm : b ≡ t*a [MOD z] := by
    apply Nat.ModEq.add_left_cancel' (b*p*t)
    have h1 : z ∣ b*p*t+b := by
      rw [show b*p*t+b=b*(p*t+1) by ring]; exact dvd_mul_of_dvd_right hzK _
    have h2 : z ∣ b*p*t+t*a := by
      apply (Nat.dvd_add_left (show z ∣ z*(t*a) from Nat.dvd_mul_right _ _)).mp
      rw [show b*p*t+t*a+z*(t*a) = b*t*(p+4*r) by
        linarith only [congrArg (· * (t*a)) hz,congrArg (· * (4*t)) he]]
      exact dvd_mul_of_dvd_right hd _
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  have hbt : b ≤ t*a := by
    by_contra! hf
    have hdiv := (Nat.modEq_iff_dvd' hf.le).mp hm.symm
    have hlow := Nat.le_of_dvd (by omega : 0 < b-t*a) hdiv
    have hhi : 4*b ≤ 4*w*a*b := Nat.mul_le_mul_right b (by nlinarith)
    have htpos : 0 < t*a := Nat.mul_pos (by omega) ha
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hbt).mp hm
  have heq : t*a = b+z*k := by omega
  have hk' : 0 < k := by
    by_contra! h0
    obtain rfl : k=0 := by omega
    simp at heq
    exact hn ⟨4*w*a*a,by rw [hz',←heq];ring⟩
  exact size ht ht4 ha hb hw hk' hz' heq

/-- The unit-family exclusion supplies the missing hypothesis. -/
theorem core_cutoff (hc : Leaves.Core p) (ht : 19 ≤ t) (ht4 : t%4 = 3)
    (hz : z+1 = 4*h) (hzK : 4*z ∣ p*t+1)
    (hr : r ∣ h^2) (hd : z ∣ p+4*r) :
    12*z ≤ (t-1)*(t-9) := by
  apply cutoff ht ht4 hz ((Nat.dvd_mul_left _ _).trans hzK) _ hr hd
  intro hsum
  have ho : p%4 = 1 := by have hm := hc.mordell; simp [Mordell] at hm;omega
  exact hc.noOne (One.Rows.hit (U:=0) (R:=0) (T:=t+1) hc.prime ho
    (.inr (.inr ⟨t,z,ht4,by omega,by rwa [mul_comm t],hsum⟩)))

/-- Equality in the local theorem, without the Core assumptions. -/
theorem equality :
    Nat.Prime 669481 ∧ 4*319 ∣ 669481*67+1 ∧ ¬ 67 ∣ 319+1 ∧
    25 ∣ 80^2 ∧ 319 ∣ 669481+4*25 ∧ 12*319 = (67-1)*(67-9) := by
  exact ⟨by norm_num, by decide⟩

end ESC.DualFactor
