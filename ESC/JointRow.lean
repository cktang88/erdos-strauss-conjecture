module

public import ESC.SquareRow

@[expose] public section

/-! Two windows of powers on the same row. A single valuation can
force a reflected solution after all the direct orientations miss. -/
namespace ESC.JointRow

variable {p q W s a h b d t : ℕ}

/-- One target and its inverse, with the actual multiplicity bound. -/
def Window (s z a h : ℕ) : Prop :=
  ∃ i ≤ h, s ∣ z+a^i ∨ s ∣ 1+z*a^i

private theorem left (hba : b ≤ h) (he : (a:ZMod s)^b = -(q:ZMod s)) :
    Window s q a h := by
  refine ⟨b,hba,.inl ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,he,add_neg_cancel]

private theorem right (hle : b ≤ d) (hbd : d ≤ b+h)
    (he : (a:ZMod s)^b = -(q:ZMod s)) (hd : (a:ZMod s)^d = 1) :
    Window s q a h := by
  refine ⟨d-b,by omega,.inr ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  have hh : -(q:ZMod s)*(a:ZMod s)^(d-b) = 1 := by
    rw [← he,← pow_add,Nat.add_sub_of_le hle,hd]
  rw [neg_mul,neg_eq_iff_eq_neg] at hh
  rw [hh,add_neg_cancel]

/-- On this row the second target is shifted by precisely t places.
The two cyclic gaps need only fit separately in the signed window. -/
theorem windows (hr : p+s=4*q*W) (hd : (a:ZMod s)^d=1)
    (hb : b < d) (hq : (a:ZMod s)^b = -(q:ZMod s))
    (ht : (a:ZMod s)^t = 4*(W:ZMod s))
    (h₁ : t ≤ 2*h+1) (h₂ : d ≤ t+2*h+1) :
    Window s q a h ∨ Window s p a h := by
  by_cases h1 : b ≤ h
  · exact .inl (left h1 hq)
  by_cases h2 : d ≤ b+h
  · exact .inl (right hb.le h2 hq hd)
  have he : (a:ZMod s)^(b+t) = -(p:ZMod s) := by
    have hx := congrArg (fun n : ℕ => (n:ZMod s)) hr
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self,add_zero] at hx
    rw [pow_add,hq,ht,hx]
    ring
  right
  by_cases h3 : b+t ≤ d
  · exact right h3 (by omega) he hd
  · have hh : (a:ZMod s)^(b+t-d) = -(p:ZMod s) := by
      rw [← he,← Nat.add_sub_of_le (show d ≤ b+t by omega),pow_add,hd,one_mul]; congr 1; omega
    exact left (by omega) hh

/-- A direct miss on the bounded powers forces the reflected window. -/
theorem reflected_of_miss (hr : p+s=4*q*W) (hd : (a:ZMod s)^d=1)
    (hb : b < d) (hq : (a:ZMod s)^b = -(q:ZMod s))
    (ht : (a:ZMod s)^t = 4*(W:ZMod s))
    (h₁ : t ≤ 2*h+1) (h₂ : d ≤ t+2*h+1)
    (hm : ¬ Window s q a h) : Window s p a h :=
  (windows hr hd hb hq ht h₁ h₂).resolve_left hm

/-- Every factor used in either window divides the given cofactor. -/
theorem atOffset (hp : 0 < p) (hr : p+s=4*q*W) (ha : a^h ∣ W)
    (hw : Window s q a h ∨ Window s p a h) : AtOffset p s := by
  have he : p+s=4*(q*W) := by rw [hr,mul_assoc]
  have hqW : q*W ∣ p*(q*W) := Nat.dvd_mul_left _ _
  have hpW : p*W ∣ p*(q*W) := Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..)
  suffices hx : ∀ z, z*W ∣ p*(q*W) → Window s z a h → AtOffset p s from
    hw.elim (hx q hqW) (hx p hpW)
  rintro z hz ⟨i,hi,ho⟩
  have hiW := (Nat.pow_dvd_pow a hi).trans ha
  rcases ho with h1|h2
  · exact atOffset_of_pair hp he ((Nat.dvd_mul_right z W).trans hz)
      (hiW.trans ((Nat.dvd_mul_left W z).trans hz)) h1
  · exact atOffset_of_pair hp he (one_dvd _) ((Nat.mul_dvd_mul_left z hiW).trans hz) h2

/-- No primality, sign, or saturation assumption is needed once the
two positions on a cycle and the divisibility of the power are given. -/
theorem force (hp : 0 < p) (hr : p+s=4*q*W) (ha : a^h ∣ W)
    (hd : (a:ZMod s)^d=1) (hb : b < d) (hq : (a:ZMod s)^b = -(q:ZMod s))
    (ht : (a:ZMod s)^t = 4*(W:ZMod s))
    (h₁ : t ≤ 2*h+1) (h₂ : d ≤ t+2*h+1) : AtOffset p s :=
  atOffset hp hr ha (windows hr hd hb hq ht h₁ h₂)

/-- In the direct window two copies of q can be retained. -/
theorem direct_square (hr : p+s=4*q*W) (ha : a^h ∣ W) (hw : Window s q a h) :
    ∃ r, r ∣ W^2 ∧ s ∣ 4*q^2*r+p := by
  obtain ⟨i,hi,ho⟩ := hw
  obtain ⟨y,hy⟩ := (Nat.pow_dvd_pow a hi).trans ha
  rcases ho with h1|h2
  · refine ⟨y,⟨a^(2*i)*y,by rw [hy,mul_comm 2 i,pow_mul];ring⟩,?_⟩
    apply (Nat.dvd_add_left (dvd_refl s)).mp
    rw [add_assoc,hr,hy, show 4*q^2*y+4*q*(a^i*y)=4*q*y*(q+a^i) by ring]
    exact dvd_mul_of_dvd_right h1 _
  · refine ⟨W*a^i,⟨y,by rw [hy];ring⟩,?_⟩
    apply (Nat.dvd_add_left (dvd_refl s)).mp
    rw [add_assoc,hr,show 4*q^2*(W*a^i)+4*q*W=4*q*W*(1+q*a^i) by ring]
    exact dvd_mul_of_dvd_right h2 _

/-- In the other window one copy suffices, using the same divisors. -/
theorem reflected_factor (hr : p+s=4*q*W) (ha : a^h ∣ W)
    (hc : s.Coprime W) (hw : Window s p a h) :
    ∃ r, r ∣ W^2 ∧ s ∣ 4*q*r+1 := by
  obtain ⟨i,hi,ho⟩ := hw
  have hiw := (Nat.pow_dvd_pow a hi).trans ha
  obtain ⟨y,hy⟩ := hiw
  rcases ho with h1|h2
  · refine ⟨y,⟨a^(2*i)*y,by rw [hy,mul_comm 2 i,pow_mul];ring⟩,?_⟩
    apply (hc.of_dvd_right (show a^i ∣ W from ⟨y,hy⟩)).dvd_of_dvd_mul_left
    rw [show a^i*(4*q*y+1)=p+a^i+s by rw [hy] at hr;linear_combination hr.symm]
    exact dvd_add h1 dvd_rfl
  · refine ⟨W*a^i,⟨y,by rw [hy];ring⟩,?_⟩
    rw [show 4*q*(W*a^i)+1=1+p*a^i+s*a^i by linear_combination a^i*hr.symm]
    exact dvd_add h2 (Nat.dvd_mul_right ..)

/-- All direct targets with the reserved square may fail. The same row
then supplies a reflected divisor retaining a single copy. -/
theorem rescue (hp : p.Prime) (hs : 0 < s) (hsp : s < p)
    (hr : p+s=4*q*W) (ha : a^h ∣ W)
    (hd : (a:ZMod s)^d=1) (hb : b < d) (hq : (a:ZMod s)^b = -(q:ZMod s))
    (ht : (a:ZMod s)^t = 4*(W:ZMod s))
    (h₁ : t ≤ 2*h+1) (h₂ : d ≤ t+2*h+1)
    (hm : ¬ ∃ r, r ∣ W^2 ∧ s ∣ 4*q^2*r+p) :
    ∃ r, r ∣ W^2 ∧ s ∣ 4*q*r+1 := by
  have hc : s.Coprime W := by
    have hu := (Nat.coprime_add_self_right.mpr (Nat.coprime_of_lt_prime hs.ne' hsp hp).symm)
    rw [hr] at hu
    exact hu.of_dvd_right (Nat.dvd_mul_left ..)
  exact reflected_factor hr ha hc
    (reflected_of_miss hr hd hb hq ht h₁ h₂ (fun h => hm (direct_square hr ha h)))

/-- An entire progression where the first seven powers in both orientations
miss the direct test and the same powers force the other orientation. -/
theorem example59 {k : ℕ} (he : W=2187*(1+59*k)) (hr : p+59=4*14561*W) :
    ¬ Window 59 14561 3 7 ∧ Window 59 p 3 7 ∧ AtOffset p 59 := by
  have hm : ¬ Window 59 14561 3 7 := by
    rintro ⟨i,hi,hx⟩
    have h : ∀ i : Fin 8, ¬ (59 ∣ 14561+3^i.val ∨ 59 ∣ 1+14561*3^i.val) := by decide
    exact h ⟨i,by omega⟩ hx
  have ha : 3^7 ∣ W := ⟨1+59*k,he⟩
  have ht : (3:ZMod 59)^14 = 4*(W:ZMod 59) := by
    rw [he]
    push_cast
    simp only [show (59:ZMod 59)=0 by decide,zero_mul,add_zero,mul_one]
    decide
  have hw := reflected_of_miss (a:=3) (b:=8) (d:=29) (t:=14) hr
    (by decide) (by decide) (by decide) (by simpa using ht)
    (by decide) (by decide) hm
  exact ⟨hm,hw,atOffset (by omega) hr ha (.inr hw)⟩

end ESC.JointRow
