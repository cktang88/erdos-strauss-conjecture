module

public import ESC.Mordell
public import ESC.One

@[expose] public section

/-! # Linking K_t divisors through a common offset -/

namespace ESC.Link

variable {p s t T d D a A k : ℕ}

/-- A divisor of K_t labels a possible first offset s. -/
structure Edge (p s t d a : ℕ) : Prop where
  divides : 4*d ∣ p*t+1
  label : s*t = 4*d*a+1

/-- The same divisor occurs at the linked first denominator. -/
theorem Edge.shared (h : Edge p s t d a) : 4*d ∣ p+s := by
  have hc : (4*d*a).Coprime (s*t) := by rw [h.label]; simp
  have hct := (hc.of_dvd_left (Nat.dvd_mul_right _ _)).of_dvd_right (Nat.dvd_mul_left t s)
  apply hct.dvd_of_dvd_mul_right
  rw [add_mul,h.label,add_comm (4*d*a),←add_assoc]
  exact Nat.dvd_add h.divides (Nat.dvd_mul_right _ _)

/-- Two indices can supply a completion even when neither K-window succeeds.
Taking k=1 gives the fixed Type II row. Taking k=p allows a mixed pair. -/
theorem join (hp : 0 < p) (h : Edge p s t d a) (H : Edge p s T D A)
    (hk : k ∣ p) (he : s ∣ a+k*A) : AtOffset p s := by
  obtain ⟨u,hu⟩ := h.shared
  obtain ⟨v,hv⟩ := H.shared
  let x := d*u
  have hx : p+s = 4*x := by unfold x; rw [hu]; ring
  have hd : d ∣ x := ⟨u,rfl⟩
  have hD : D ∣ x := ⟨v,Nat.mul_left_cancel (by decide : 0 < 4) (by rw [←hx,hv]; ring)⟩
  apply atOffset_of_pair hp hx (Nat.mul_dvd_mul hk hd) (dvd_mul_of_dvd_right hD _)
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right he (4*d*D))).mpr
  exact ⟨D*t+k*d*T,by
    linarith only [congrArg (D * ·) h.label,congrArg (fun n => k*d*n) H.label]⟩

/-- Obtain an edge with a short offset using a single unsigned remainder. -/
theorem short_edge (hp : p%4 = 1) (ht : t%4 = 3) (hd : 4*d ∣ p*t+1) :
    ∃ s a, Edge p s t d a ∧ s%4 = 3 ∧ s < 4*d := by
  have hd' := Nat.pos_of_dvd_of_pos hd (by omega)
  let s := 4*d-p%(4*d)
  have hl := Nat.mod_lt p hd'
  have hmod : p%(4*d)%4 = 1 := by rw [Nat.mod_mod_of_dvd p (Nat.dvd_mul_right _ _)]; exact hp
  have hs : s%4 = 3 := by unfold s; omega
  have hsum : 4*d ∣ p+s := ⟨1+p/(4*d),by
    rw [mul_add,mul_one]; unfold s; have := Nat.mod_add_div p (4*d); omega⟩
  have hv : 4*d ∣ s*t-1 := by
    apply (Nat.dvd_add_iff_left hd).mpr
    have : 1 ≤ s*t := Nat.mul_pos (by omega) (by omega)
    rw [show s*t-1+(p*t+1) = (p+s)*t by rw [add_mul]; omega]
    exact dvd_mul_of_dvd_left hsum _
  obtain ⟨a,ha⟩ := hv
  have := Nat.mul_pos (by omega : 0 < s) (by omega : 0 < t)
  exact ⟨s,a,⟨hd,by omega⟩,hs,by unfold s; omega⟩

/-- A common short offset forces the lcm to be small compared to each
divisor. Otherwise it already supplies the unit quotient. -/
theorem separated (hp : p.Prime) (ho : p%4 = 1) (hs : s%4 = 3)
    (h : Edge p s t d a) (H : Edge p s t D A) (hlt : s < 4*d)
    (hn : ¬ One.UnitHit p) : 2 * Nat.lcm d D < d*t := by
  let G := Nat.lcm d D
  have join_dvd {n : ℕ} (hd : 4*d ∣ n) (hD : 4*D ∣ n) : 4*G ∣ n := by
    rw [show 4*G = Nat.lcm (4*d) (4*D) by unfold G; exact (Nat.lcm_mul_left ..).symm]
    exact Nat.lcm_dvd hd hD
  have hx : 4*G ∣ p+s := join_dvd h.shared H.shared
  have hv : 4*G ∣ s*t-1 := join_dvd ⟨a,by have := h.label; omega⟩ ⟨A,by have := H.label; omega⟩
  obtain ⟨b,hb⟩ := hv
  have hp' : 0 < 4*G := Nat.pos_of_dvd_of_pos hx (by omega)
  have ht : 0 < t := Nat.pos_of_mul_pos_left (show 0 < s*t by have := h.label; omega)
  have hst := Nat.le_mul_of_pos_right s ht
  have hbig : 2 ≤ b := by
    by_contra! bad
    have he : s*t = 4*G+1 := by
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> simp at hb <;> omega
    exact hn (One.Rows.hit hp ho (U:=0) (R:=s+1) (T:=0)
      (.inr (.inl ⟨s,G,hs,by omega,hx,⟨t,he.symm⟩⟩)))
  change 2*G < d*t
  have hle := Nat.mul_le_mul_left (4*G) hbig
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt ht
  rw [mul_assoc 4 d t] at hlt'
  omega

/-- A missed unit family separates all prime labels at a fixed t,
including repetitions of the same prime. -/
theorem prime_labels (hp : p.Prime) (ho : p%4 = 1) (hs : s%4 = 3)
    (h : Edge p s t d a) (H : Edge p s t D A) (ha : a.Prime) (hA : A.Prime)
    (hn : ¬ One.UnitHit p) : d = D := by
  have eq : 4*d*a = 4*D*A := Nat.add_right_cancel (h.label.symm.trans H.label)
  by_cases he : a = A
  · rw [←he] at eq
    have := Nat.mul_right_cancel ha.pos eq
    omega
  obtain ⟨u,hu⟩ := h.shared
  obtain ⟨v,hv⟩ := H.shared
  have hD := Nat.pos_of_dvd_of_pos H.shared (show 0 < p+s by omega)
  have rel : A*u = a*v := by
    apply Nat.mul_left_cancel hD
    linarith only [congrArg (· * u) eq,congrArg (a * ·) (hu.symm.trans hv)]
  have hd : a ∣ u := ((Nat.coprime_primes ha hA).mpr he).dvd_of_dvd_mul_left
    (by rw [rel]; exact Nat.dvd_mul_right _ _)
  obtain ⟨w,hw⟩ := hd
  have hg : 4*(d*a) ∣ p+s := ⟨w,by rw [hu,hw]; ring⟩
  exact False.elim (hn (One.Rows.hit hp ho (U:=0) (R:=s+1) (T:=0)
    (.inr (.inl ⟨s,d*a,hs,by omega,hg,⟨t,by rw [h.label]; ring⟩⟩))))

/-- In the absence of a unit hit, K₃ supplies a distinct target offset
for every divisor, with the same label 2 throughout. -/
theorem three (hp : p.Prime) (ho : p%4 = 1) (hn : ¬ One.UnitHit p)
    (hd : 4*d ∣ p*3+1) : ∃ s, Edge p s 3 d 2 ∧ s%4 = 3 ∧ 3*s = 8*d+1 := by
  obtain ⟨s,a,h,hs,hl⟩ := short_edge ho (by decide : 3%4=3) hd
  have he := h.label
  have ha : a < 3 := Nat.lt_of_mul_lt_mul_left (a:=4*d) (by omega)
  interval_cases a
  · simp at he
  · exact False.elim (hn (One.Rows.hit hp ho (U:=0) (R:=s+1) (T:=0)
      (.inr (.inl ⟨s,d,hs,by omega,h.shared,⟨3,by omega⟩⟩))))
  · exact ⟨s,h,hs,by omega⟩

theorem example_944329 : AtOffset 944329 47 :=
  join (s:=47) (by decide) (t:=603) (T:=55) (d:=109) (D:=19) (a:=65) (A:=34)
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (dvd_refl 944329) (by decide)

theorem example_171292489 : AtOffset 171292489 35 :=
  join (s:=35) (by decide) (t:=3) (T:=215) (d:=13) (D:=57) (a:=2) (A:=33)
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (one_dvd _) (by decide)

end ESC.Link
