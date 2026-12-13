module

public import ESC.Unitary
public import ESC.LargeG

@[expose] public section

/-! Which large-prime G witnesses survive the earlier exclusions?
The size and direct-inverse restrictions here only apply to this family. -/

namespace ESC.GWindow

open Leaves
variable {p q t k a d s e : ℕ}

/-- A single surviving choice in the G enumeration. -/
structure Row (p t k a q d : ℕ) : Prop where
  small : k ∣ 6
  split : a ∣ k
  shift : 4*k ∣ t+1
  large : 6*t < q
  eq : p*t+1 = 4*d*k*q
  pair : t ∣ a + k/a*q

theorem Row.factor (h : Row p t k a q d) :
    p*t+1 = 4*d*a*(k/a*q) := by
  rw [h.eq,← mul_assoc, mul_assoc (4*d) a,Nat.mul_div_cancel' h.split]

theorem Row.solve (h : Row p t k a q d) (hp : p.Prime) : Sol p := by
  have : 4 ∣ t+1 := (Nat.dvd_mul_right _ _).trans h.shift
  apply Windows.sol (S:=0) (E:=t+1) (B:=0) (C:=0) hp
  exact .inr (.inl ⟨t,a,k/a*q,d,by omega,by omega,by rw [h.factor];ring,h.pair⟩)

theorem of_entry (hp : p%24 = 1) (ht : t%4=3) (hq : q.Prime)
    (hbig : 6*t < q) (hqt : q ∣ p*t+1) (hk : k ∣ 6) (ha : a ∣ k)
    (hd : e ∣ a+k/a*q) (he : 4*k ∣ e+1) (hh : q ∣ p+e ∨ q ∣ p*e+1) :
    e=t ∧ ∃ d, Row p t k a q d := by
  obtain ⟨hno,hiff⟩ := LargeG.orientation hk ha hd he ht hq hbig hqt
  have het := hiff.mp (hh.resolve_left hno)
  subst e
  have h24 : 4*k ∣ 24 := Nat.mul_dvd_mul_left 4 hk
  have h1 : p ≡ 1 [MOD 4*k] := (show p ≡ 1 [MOD 24] from hp).of_dvd h24
  have h2 : 4*k ∣ p*t+1 := by
    apply (((h1.mul_right t).add_right 1).dvd_iff (dvd_refl _)).mpr
    simpa using he
  have hc : (4*k).Coprime q :=
    (Nat.coprime_of_lt_prime (Nat.pos_of_dvd_of_pos h24 (by decide)).ne'
      (by have := Nat.le_of_dvd (by omega : 0 < t+1) he;omega) hq).symm
  obtain ⟨d,hf⟩ := hc.mul_dvd_of_dvd_of_dvd h2 hqt
  exact ⟨rfl,d,hk,ha,he,hbig,by rw [hf];ring,hd⟩

theorem Row.root (h : Row p t k a q d) (hc : Core p) (hf : ¬ First p) :
    Root p t a d := by
  have hk := Nat.pos_of_dvd_of_pos h.small (by decide)
  have hka := Nat.le_of_dvd hk h.split
  have h4 : 4 ∣ t+1 := (Nat.dvd_mul_right _ _).trans h.shift
  have hv : 0 < k/a := Nat.div_pos hka (Nat.pos_of_dvd_of_pos h.split hk)
  have hvq := Nat.le_mul_of_pos_left q hv
  have := Nat.le_of_dvd (by decide : 0 < 6) h.small
  have := h.large
  exact (Unitary.ordered_root hc (by omega) (by omega) h.factor h.pair).resolve_left hf

theorem Row.five (h : Row p t k a q d) (hc : Core p) (hf : ¬ First p) :
    (k,a) ∈ [(2,2),(3,3),(6,2),(6,3),(6,6)] := by
  have h1 := (h.root hc hf).nonunit
  have hk := h.small
  have ha := h.split
  have h6 := Nat.le_of_dvd (by decide : 0 < 6) hk
  have h2 := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hk (by decide)) ha
  interval_cases k <;> interval_cases a <;> first | decide | contradiction

/-- For this family the two linked offsets agree modulo 4a. -/
theorem gap (h : Row p t k a q d) (hlt : t < s) (he : t*s=4*d*a^2+1) :
    t+4*a ≤ s := by
  have ht : 4*a ∣ t+1 := (Nat.mul_dvd_mul_left _ h.split).trans h.shift
  have h1 : 4*a ∣ t*s+s := by
    rw [← one_mul s,← mul_assoc t, mul_one,one_mul,← add_one_mul]
    exact dvd_mul_of_dvd_left ht _
  have h2 : 4*a ∣ s+1 := by
    rw [he,add_assoc,add_comm 1] at h1
    exact (Nat.dvd_add_right (show 4*a ∣ 4*d*a^2 from ⟨d*a,by ring⟩)).mp h1
  have hd := Nat.dvd_sub h2 ht
  rw [Nat.add_sub_add_right] at hd
  have := Nat.le_of_dvd (by omega : 0 < s-t) hd
  omega

/-- In the remaining branch the G pair is already visible at the
least inverse residues, with quotient a. No lift is needed. -/
theorem direct (h : Row p t k a q d) (hc : Core p) (hf : ¬ First p)
    (ht : 19 ≤ t) :
    ∃ s, t+4*a ≤ s ∧ Inverse.Data p (d*a) s t a := by
  have hr := h.root hc hf
  obtain ⟨s,hlt,he⟩ := hr.other
  have ha := Nat.le_of_dvd (by decide : 0 < 6) (h.split.trans h.small)
  have hd := hr.lower
  have ha1 := hr.nonunit
  have hs : s < 4*(d*a) := by
    have hsp : 1 < s := by omega
    have hf' := Nat.mul_le_mul_right s (show a+1 ≤ t by omega)
    by_contra! hle
    linarith only [hf',he,Nat.mul_le_mul_right a hle,hsp]
  refine ⟨s,gap h hlt he,by omega,hs,by omega,by omega,by linarith only [he],?_⟩
  obtain ⟨u,hu⟩ := h.pair
  refine ⟨u,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < t by omega)
  linarith only [h.factor,he,congrArg (4*d*a * ·) hu]

theorem window (h : Row p t k a q d) (hc : Core p) (hf : ¬ First p)
    (ht : 19 ≤ t) :
    q*(t+4*a-1) < a*p ∧ t*(t+23) < p := by
  obtain ⟨s,hst,_,_,_,_,he,_⟩ := direct h hc hf ht
  have ha := Nat.le_of_dvd (by decide : 0 < 6) (h.split.trans h.small)
  have hk := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h.small (by decide)) h.split
  have ha0 := Nat.pos_of_dvd_of_pos (h.split.trans h.small) (by decide)
  have hbig := h.large
  have hl : a^2 < q*k*(t-1) := by
    have ha2 := Nat.pow_le_pow_left ha 2
    have hq := Nat.le_mul_of_pos_right q (show 0 < k by omega)
    have htk := Nat.le_mul_of_pos_right (q*k) (show 0 < t-1 by omega)
    omega
  have hq : q*(t+4*a-1) < a*p := by
    by_contra! hh
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul hk hh) (le_refl t)
    have hm := Nat.mul_le_mul_left (q*k*t) hst
    have h1 : t+4*a-1+1 = t+4*a := by omega
    have h2 : t-1+1 = t := by omega
    linarith only [hl,hmul,hm,congrArg (q*k*t * ·) h1,congrArg (q*k * ·) h2,
      congrArg (q*k * ·) he,congrArg (a^2 * ·) h.eq]
  refine ⟨hq,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=a)
  have h1 : t+4*a-1+1 = t+4*a := by omega
  have h2 := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (t-1) ha)
  have h3 := Nat.mul_lt_mul_of_pos_right hbig (show 0 < t+4*a-1 by omega)
  linarith only [hq,h2,h3,congrArg (6*t * ·) h1,
    congrArg (a*t * ·) (show t-1+1=t by omega),congrArg (6*t * ·) (show t-1+1=t by omega)]

end ESC.GWindow
