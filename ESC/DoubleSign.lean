module

public import ESC.Exchange
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! The reciprocal mark at an auxiliary input excludes every
direct orientation on that same input as modulus. -/
namespace ESC.DoubleSign

variable {p q s a b d j w : ℕ}

/-- For q | p+s with q>s>3, the simple auxiliary mark at s
rules out every ordered direct mark at q. No primality required. -/
theorem exclusion (hs : 3 < s) (hq : s < q) (hdiv : q ∣ p+s)
    (haux : s ∣ 4*q+1) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hprod : q+1=4*d*a*b) : ¬ q ∣ a+p*b := by
  rintro ⟨V,hV⟩
  obtain ⟨Z,hZ⟩ := hdiv
  have haq : a < q := by
    have := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a (show 4 ≤ 4*d by omega))
    nlinarith
  have hzv : V ≤ Z*b := by
    by_contra! h
    have := Nat.mul_le_mul_left q (show Z*b+1 ≤ V by omega)
    nlinarith [congrArg (· * b) hZ]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hzv
  have he : s*b=a+k*q := by linear_combination b*hZ - hV + q*hk
  by_cases hk0 : k=0
  · rw [hk0,zero_mul,add_zero] at he
    have h1 : s ∣ 4*(q+1) := ⟨16*d*b*b,by rw [hprod,← he];ring⟩
    have h3 : s ∣ 3 := (Nat.dvd_add_left haux).mp (by convert h1 using 1;omega)
    exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
  have hkb : k < b := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right q h]
  have hbal : s*b+k=a+4*d*a*k*b := by linear_combination he + k*hprod
  have hka : k ≤ a := by
    have hm := congrArg (· % b) hbal
    simp only [Nat.add_mul_mod_self_right,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hkb] at hm
    exact hm ▸ Nat.mod_le a b
  have hsa : 4*a ≤ s := by
    have h1 : 4*a ≤ 4*d*a*k :=
      calc
        _ ≤ 4*d*a := Nat.mul_le_mul_right a (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_of_mul_le_mul_right
      (le_trans (Nat.mul_le_mul_right b h1) (by omega)) hb
  obtain ⟨v,hv⟩ := haux
  have hbv : s*(4*b)+k = 4*a+s*(k*v) := by linear_combination 4*he + k*hv
  by_cases h : 4*b ≤ k*v
  · have := Nat.mul_le_mul_left s h
    omega
  · have := Nat.mul_le_mul_left s (show k*v+1 ≤ 4*b by omega)
    rw [Nat.mul_add,mul_one] at this
    omega

/-- Exact overlap for a prescribed ordered pair. The only overlap
arises at the complementary factor 3. -/
theorem overlap (hs : 3 < s) (hs4 : s%4=3) (hdiv : q ∣ p+s)
    (haux : s ∣ 4*q+1) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hprod : q+1=4*d*a*b) :
    q ∣ a+p*b ↔ 3*s=4*q+1 ∧ b=3*a := by
  have hq : 3 ≤ q := by
    have := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a (show 4 ≤ 4*d by omega))
    nlinarith
  have hr (he : 3*s=4*q+1) : q ∣ 3*p+1 := by
    obtain ⟨v,hv⟩ := hdiv
    exact (Nat.dvd_add_left (show q ∣ 4*q by simp)).mp
      ⟨3*v,by linear_combination 3*hv - he⟩
  constructor
  · intro hx
    have hsq : q ≤ s := le_of_not_gt
      (fun h => exclusion hs h hdiv haux ha hb hd hprod hx)
    obtain ⟨v,hv⟩ := haux
    have hv3 : v%4=3 := by
      have h := congrArg (· % 4) hv
      rw [Nat.mul_mod,hs4] at h
      omega
    have he : 3*s=4*q+1 := by
      have : v < 7 := by
        by_contra! h
        nlinarith
      rw [show v=3 by omega] at hv
      omega
    have hm : q ∣ b+p*b*3 := by
      obtain ⟨w,hw⟩ := hr he
      exact ⟨w*b,by linear_combination b*hw⟩
    have eq : 3*a % q = b % q := by
      apply Nat.ModEq.add_right_cancel' (p*b*3)
      exact (Nat.mod_eq_zero_of_dvd (show q ∣ 3*a+p*b*3 by
        rw [show 3*a+p*b*3=(a+p*b)*3 by ring]
        exact dvd_mul_of_dvd_left hx _)).trans (Nat.mod_eq_zero_of_dvd hm).symm
    have ha4 : 4*a ≤ q+1 := by
      rw [hprod]
      exact le_trans (Nat.mul_le_mul_right a (by omega : 4 ≤ 4*d))
        (Nat.le_mul_of_pos_right _ hb)
    have hb4 : 4*b ≤ q+1 := by
      rw [hprod]
      exact Nat.mul_le_mul_right b (by nlinarith)
    have h3 : q ≠ 3 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 3*a < q),Nat.mod_eq_of_lt (by omega : b < q)] at eq
    exact ⟨he,eq.symm⟩
  · rintro ⟨he,rfl⟩
    rw [show a+p*(3*a)=(3*p+1)*a by ring]
    exact dvd_mul_of_dvd_left (hr he) a

open scoped NumberTheorySymbols

/-- Attach both signs and an actual auxiliary solution at a prime divisor.
The hypotheses allow any cofactor and orders of the two offsets. -/
theorem paired (hq : q.Prime) (hp : p=1+4*w) (hj : s+1=4*j)
    (hs : 3 < s) (hsp : s < p) (hdiv : q ∣ w+j) (haux : s ∣ 4*q+1) :
    J(q | p) = -1 ∧ J(q | s) = -1 ∧ Sol p ∧
    ∃ v, Exchange.Route p q 1 1 1 w j v := by
  have h4 : 4*q ∣ s+p := by
    rw [show s+p=4*(w+j) by omega]
    exact Nat.mul_dvd_mul_left _ hdiv
  obtain ⟨t,ht⟩ := haux
  have ht3 : t%4=3 := by
    have h := congrArg (· % 4) ht
    rw [Nat.mul_mod,show s%4=3 by omega] at h
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show t/4+1≠0 by omega)
  have he : s*(v+1)=q+j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    have hv' : t+1=4*(v+1) := by omega
    linear_combination hj - s*hv' - ht
  have hjq : j < q := by nlinarith
  have hred : q.Coprime w := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hw
    exact Nat.not_dvd_of_pos_of_lt (by omega) hjq ((Nat.dvd_add_right hw).mp hdiv)
  have H : Exchange.Route p q 1 1 1 w j (v+1) := by
    refine ⟨hq.pos,by decide,one_dvd _,by decide,by decide,by omega,by omega,
      by simpa using hp,hred,?_,hdiv,by simpa using (by omega : 4*j ≤ p)⟩
    simp only [mul_one]
    linear_combination he - (v+1)*hj
  have hjp := typeI_sign (a:=1) (e:=t) (by omega : p%4=1) hq.pos h4
    (by simpa using ht.symm)
  exact ⟨hjp,(sign_flip_modulus (Nat.odd_iff.mpr (by omega))
    (Nat.odd_iff.mpr (by omega)) hq.pos h4).trans hjp,H.solve,_,H⟩


/-- A progression sharing both candidate primes at the same offset.
The prime 419 succeeds and the prime 71 misses despite the same signs. -/
theorem progression (k : ℕ) (he : p=156955681+1074533880*k) :
    p%840=1 ∧ J(43 | p) = -1 ∧
    4*71 ∣ 43+p ∧ J(71 | p) = -1 ∧ J(71 | 43) = -1 ∧ ¬ 43 ∣ 4*71+1 ∧
    4*419 ∣ 43+p ∧ J(419 | p) = -1 ∧ J(419 | 43) = -1 ∧ Sol p ∧
    ∃ v, Exchange.Route p 419 1 1 1 (p/4) 11 v := by
  have h71 : 4*71 ∣ 43+p := by omega
  have h419 : 4*419 ∣ 43+p := by omega
  have h71s : J(71 | 43) = -1 := by norm_num
  have h71p := sign_flip_modulus (Nat.odd_iff.mpr (by omega))
    (show Odd 43 by decide) (by decide : 0 < 71) h71
  have h43p : J(43 | p) = -1 := by
    change J((43:ℕ) | p) = -1
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p%4=1)
      (by decide : Odd 43)]
    have h : J(p | 43) = J(5 | 43) := by
      apply jacobiSym.mod_left'
      omega
    rw [h]
    norm_num
  exact ⟨by omega,h43p,h71,h71p.symm.trans h71s,h71s,by decide,h419,
    paired (q:=419) (s:=43) (j:=11) (w:=p/4) (by norm_num) (by omega) (by decide) (by decide) (by omega)
      ⟨93649+641130*k,by omega⟩ (by decide)⟩
end ESC.DoubleSign
