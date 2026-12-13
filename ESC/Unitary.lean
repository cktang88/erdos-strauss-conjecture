module

public import ESC.Leaves

@[expose] public section

/-! Primitive opposite pairs at a fixed reciprocal offset. -/

namespace ESC.Unitary

open Leaves
open scoped NumberTheorySymbols

variable {p t a v d : ℕ}

/-- The two complementary divisors of (pt+1)/(4d) are coprime. -/
def HitAt (p t : ℕ) : Prop :=
  ∃ a d v : ℕ, Root p t a d ∧ a < v ∧ a.Coprime v ∧ p*t+1 = 4*d*a*v

/-- Neither the order nor the multiplier d is prescribed. -/
def Opposite (p t : ℕ) : Prop :=
  ∃ a d v : ℕ, p*t+1 = 4*d*a*v ∧ t ∣ a+v

theorem HitAt.second (hh : HitAt p t) : Second p := by
  obtain ⟨a,d,v,hr,_,_,he⟩ := hh
  exact ⟨t,a,d,hr,v,he⟩

theorem root_iff (eq : p*t+1 = 4*d*a*v) :
    t ∣ 4*d*a^2+1 ↔ t ∣ a+v := by
  have hc : t.Coprime (4*d*a) :=
    (show t.Coprime (p*t+1) by simp).of_dvd_right ⟨v,eq⟩
  have hf : 4*d*a*(a+v) = (4*d*a^2+1)+t*p := by linarith only [eq]
  have ht : t ∣ (4*d*a^2+1)+t*p ↔ t ∣ 4*d*a^2+1 := Nat.dvd_add_left (Nat.dvd_mul_right t p)
  rw [← hf] at ht
  exact ⟨fun h => hc.dvd_of_dvd_mul_left (ht.mpr h),
    fun h => ht.mp (dvd_mul_of_dvd_right h _)⟩

theorem of_root (hr : Root p t a d) (hd : 4*d*a ∣ p*t+1) : Opposite p t := by
  obtain ⟨v,hv⟩ := hd
  exact ⟨a,d,v,hv,(root_iff hv).mp hr.congruence⟩

/-- Absorb the entire square of the common divisor in d. This does not
require a unitary divisor of the full row K, only of K/d. -/
theorem normalize (ht : t%4 = 3) (h : Opposite p t) :
    ∃ a d v : ℕ, a < v ∧ a.Coprime v ∧ p*t+1 = 4*d*a*v ∧ t ∣ a+v := by
  obtain ⟨x,d,y,he,hs⟩ := h
  have hx : 0 < x := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
    (show 0 < 4*d*x*y by omega))
  let g := x.gcd y
  let a := x/g
  let v := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ea : g*a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ev : g*v = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hc : a.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hd : t.Coprime g :=
    (show t.Coprime (p*t+1) by simp).of_dvd_right
      ⟨4*d*a*y, by rw [he,← ea];ring⟩
  have ht' : t ∣ a+v := hd.dvd_of_dvd_mul_left (by rwa [mul_add,ea,ev])
  have he' : p*t+1 = 4*(d*g^2)*a*v := by rw [he,← ea,← ev];ring
  rcases lt_trichotomy a v with hlt|heq|hgt
  · exact ⟨a,d*g^2,v,hlt,hc,he',ht'⟩
  · have h1 : a = 1 := hc.eq_one_of_dvd (by rw [heq])
    have : t ≤ 1+1 := Nat.le_of_dvd (by decide) (by rwa [← heq,h1] at ht')
    omega
  · exact ⟨v,d*g^2,a,hgt,hc.symm,by rw [he']; ring, by rwa [add_comm]⟩

/-- Preserve the given a and d when the shorter fixed branch fails.
No coprimality is needed for this step. -/
theorem ordered_root (h : Core p) (ht : t%4 = 3)
    (hav : a < v) (eq : p*t+1 = 4*d*a*v) (hsum : t ∣ a+v) :
    First p ∨ Root p t a d := by
  have hp := h.prime.pos
  have hm := h.mordell
  have ho : p%4 = 1 := by simp [Mordell] at hm; omega
  have h4 := Nat.pos_of_mul_pos_right (show 0 < 4*d*a*v by omega)
  have ha := Nat.pos_of_mul_pos_left h4
  have hd := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h4)
  have hv : 0 < v := by omega
  have han : 1 < a := by
    by_contra! hlt
    have ha1 : a = 1 := by omega
    have hr : One.Rows p 0 0 (t+1) := by
      refine .inr (.inr ⟨t,v,ht,by omega,⟨d,?_⟩,?_⟩)
      · rw [mul_comm t,eq,ha1]; ring
      · rwa [add_comm,← ha1]
    exact h.noOne (hr.hit h.prime ho)
  obtain ⟨s,hst⟩ := (root_iff eq).mpr hsum
  have hs : 0 < s := Nat.pos_of_mul_pos_left (show 0 < t*s by omega)
  obtain ⟨u,hu⟩ := hsum
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (show 0 < t*u by omega)
  have hx : p+s = 4*d*a*u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < t by omega)
    linarith only [eq,hst,congrArg (4*d*a * ·) hu]
  have hsp : s < p := by
    have hl := Nat.mul_le_mul_left (4*d*a) (show a+1 ≤ v by omega)
    have hh : t*s < t*p := by linarith only [hst,eq,hl,Nat.le_mul_of_pos_right 4 (Nat.mul_pos hd ha)]
    exact lt_of_mul_lt_mul_left' hh
  have hb : 2*a*d < p := by
    have := Nat.le_mul_of_pos_right (4*d*a) hu'
    linarith
  have hsd : 4*d ∣ s+p := ⟨a*u,by rw [add_comm,hx];ring⟩
  have hs3 : s%4 = 3 := by
    have := (Nat.dvd_mul_right 4 d).trans hsd
    omega
  have hsign := typeI_sign (a:=a) (e:=t) ho hd hsd (by linarith only [hst])
  have h11 : 11 ≤ d := by
    by_contra! hlt
    have := hm.small_symbol hd hlt
    omega
  have hn := off_diagonal h hd hsign (s:=s) (t:=t)
    ⟨4*a*u,by rw [hx];ring⟩ ⟨4*a*v,by rw [eq];ring⟩
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · have h19 : 19 ≤ s := by
      by_contra! hsmall
      apply (fourthResidual_iff_no_small_offset hp).mp h.survives s hs (by omega)
      refine ⟨d*a*u,d*u*v,p*d*a*v,by rw [hx];ring,by positivity,by positivity,by positivity,?_⟩
      have he : 4*u*a*d*v = a*p+u+p*v := by
        linarith only [congrArg (u * ·) eq,congrArg (p * ·) hu]
      unfold Eqn
      calc
        _ = (4*u*a*d*v)*(p*d^2*u*v*a) := by ring
        _ = (a*p+u+p*v)*(p*d^2*u*v*a) := by rw [he]
        _ = _ := by ring
    have hslt := Nat.mul_lt_mul_of_pos_right hlt hs
    exact .inl ⟨s,a,d,⟨h11,hsign,han,hb,hs3,by rw [sq];omega,
      ⟨t,by rw [hst,mul_comm]⟩⟩,h19,u,hx⟩
  · have htlt := Nat.mul_lt_mul_of_pos_left hgt (show 0 < t by omega)
    exact .inr ⟨h11,hsign,han,hb,ht,by rw [sq];omega,⟨s,hst⟩⟩

/-- For a primitive ordered pair identify the fixed offset s. The fourth
exclusion gives its lower bound. No inequality between s and t is assumed. -/
theorem ordered (h : Core p) (ht : t%4 = 3)
    (hav : a < v) (hc : a.Coprime v) (eq : p*t+1 = 4*d*a*v) (hsum : t ∣ a+v) :
    First p ∨ HitAt p t := by
  exact (ordered_root h ht hav eq hsum).imp_right fun hr => ⟨a,d,v,hr,hav,hc,eq⟩

/-- With the fixed branch excluded, normalizing an arbitrary reciprocal hit
preserves the exact offset, even if t is composite. -/
theorem iff_opposite (h : Core p) (hn : ¬ First p) : HitAt p t ↔ Opposite p t := by
  constructor
  · rintro ⟨a,d,v,hr,_,_,he⟩
    exact of_root hr ⟨v,he⟩
  · intro hh
    have ht : t%4 = 3 := by
      obtain ⟨a,d,v,he,_⟩ := hh
      have hm := h.mordell
      have hp : p%4 = 1 := by simp [Mordell] at hm;omega
      have h4 : 4 ∣ p*t+1 := ⟨d*a*v,by rw [he];ring⟩
      have ht : (p*t)%4 = 3 := by omega
      rw [Nat.mul_mod,hp] at ht
      omega
    obtain ⟨a,d,v,hav,hc,he,hs⟩ := normalize ht hh
    exact (ordered h ht hav hc he hs).resolve_left hn

theorem conjecture_iff_remaining :
    Conjecture ↔ ∀ p, Core p → ¬ First p → ∃ t, HitAt p t := by
  rw [Leaves.conjecture_iff_remaining]
  constructor
  · intro h p hc hn
    obtain ⟨t,a,d,hr,hd⟩ := h p hc hn
    exact ⟨t,(iff_opposite hc hn).mpr (of_root hr hd)⟩
  · intro h p hc hn
    obtain ⟨t,ht⟩ := h p hc hn
    exact ht.second

/-- Membership in the unrestricted divisor support suffices. The two given
divisors can overlap and need not divide K jointly. -/
theorem of_divisors {K : ℕ} (he : p*t+1 = 4*K) (ha : a ∣ K)
    (hv : v ∣ K) (hs : t ∣ a+v) : Opposite p t := by
  have hK : 0 < K := by omega
  let g := a.gcd v
  let A := a/g
  let V := v/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos ha hK)
  have ea : g*A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a v)
  have ev : g*V = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right a v)
  have hc : A.Coprime V := Nat.coprime_div_gcd_div_gcd hg
  have hd : t.Coprime g :=
    (show t.Coprime (p*t+1) by simp).of_dvd_right
      ((Nat.gcd_dvd_left a v).trans (ha.trans ⟨4, by rw [he,mul_comm]⟩))
  have ht : t ∣ A+V := hd.dvd_of_dvd_mul_left (by rwa [mul_add,ea,ev])
  obtain ⟨d,hd'⟩ := hc.mul_dvd_of_dvd_of_dvd
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a v)).trans ha)
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a v)).trans hv)
  exact ⟨A,d,V,by rw [he,hd'];ring,ht⟩

theorem iff_divisors {K : ℕ} (h : Core p) (hn : ¬ First p) (he : p*t+1 = 4*K) :
    HitAt p t ↔ ∃ a v : ℕ, a ∣ K ∧ v ∣ K ∧ t ∣ a+v := by
  rw [iff_opposite h hn]
  constructor
  · rintro ⟨a,d,v,he',hs⟩
    have hk : K = d*a*v := by linarith only [he,he']
    exact ⟨a,v,⟨d*v,by rw [hk];ring⟩,⟨d*a,by rw [hk];ring⟩,hs⟩
  · rintro ⟨a,v,ha,hv,hs⟩
    exact of_divisors he ha hv hs

end ESC.Unitary
