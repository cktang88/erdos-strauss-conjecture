module

public import ESC.Minimum

@[expose] public section

/-! A fixed divisor can meet the mark at only one label. -/

namespace ESC.Exchange

variable {x y a b M j k ρ : ℕ}

/-- The Vieta jump preserves the common residue modulo four.
The small root at the bottom of the descent has to be one. -/
theorem root_class (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hxy : x ≤ y)
    (hm : x%4=y%4) (he : x^2+y^2+4*a=(2+4*a*b)*x*y) :
    b=1 ∧ x%4=1 := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    have hy : 0 < y := by omega
    have hle : y ≤ (2+4*a*b)*x :=
      Nat.le_of_mul_le_mul_right (by nlinarith only [he]) hy
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hle
    have hp : y*z=x^2+4*a := by
      symm
      linear_combination he + y*hz
    have hz0 := Nat.pos_of_mul_pos_left (show 0 < y*z by rw [hp]; positivity)
    rcases lt_or_ge z x with hzx | hzx
    · have he' : z^2+x^2+4*a=(2+4*a*b)*z*x := by
        linear_combination hp.symm - z*hz
      have hm' : z%4=x%4 := by
        rw [show (2+4*a*b)*x=2*x+4*(a*b*x) by ring] at hz
        omega
      obtain ⟨h1,h2⟩ := ih z hzx hz0 hzx.le hm' he'
      exact ⟨h1,hm'.symm.trans h2⟩
    · have h : x*(y+z) ≤ x^2+y*z := by
        obtain ⟨m,hm'⟩ := Nat.exists_eq_add_of_le hxy
        obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hzx
        rw [hm',hn]
        nlinarith
      rw [← hz,hp] at h
      have h1 : b*x^2 ≤ 1 :=
        Nat.le_of_mul_le_mul_left (by nlinarith only [h]) (show 0 < 4*a by omega)
      have h2 := Nat.le_mul_of_pos_left (x^2) hb
      have h3 := Nat.le_mul_of_pos_right b (show 0 < x^2 by positivity)
      have : x=1 := by nlinarith
      exact ⟨by omega,by omega⟩

/-- The exact gap test and a successful first mark are incompatible.
Only the two congruences and the shared square are needed. -/
theorem no_double_label (hj : 0 < j) (hk : j < k) (hs : 4*j-1 ∣ 4*ρ+1)
    (ht : 4*k-1 ∣ 4*ρ+1) (hd : ρ ∣ (k-j)^2) : False := by
  let g := (4*j-1).gcd (4*k-1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨x,hx⟩ := (Nat.gcd_dvd_left (4*j-1) (4*k-1) : g ∣ 4*j-1)
  obtain ⟨y,hy⟩ := (Nat.gcd_dvd_right (4*j-1) (4*k-1) : g ∣ 4*k-1)
  change 4*j-1=g*x at hx
  change 4*k-1=g*y at hy
  have hx0 : 0 < x := Nat.pos_of_mul_pos_left (show 0 < g*x by omega)
  have hc : g.Coprime (4*ρ) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_right (Nat.gcd_dvd_right g (4*ρ))).mp
    exact (Nat.gcd_dvd_left g _).trans ((Nat.gcd_dvd_left _ _).trans hs)
  obtain ⟨hc4,hcr⟩ := Nat.coprime_mul_iff_right.mp hc
  have hδ : g ∣ k-j := by
    apply hc4.dvd_of_dvd_mul_left
    rw [show 4*(k-j)=(4*k-1)-(4*j-1) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  obtain ⟨d,hd'⟩ := hδ
  have hxy : y=x+4*d := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add,show g*(4*d)=4*(g*d) by ring]
    omega
  rw [hd',mul_pow] at hd
  obtain ⟨a,ha⟩ := (hcr.symm.pow_right 2).dvd_of_dvd_mul_left hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (show 0 < g*d by omega)
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (show 0 < ρ*a by rw [← ha]; positivity)
  have hmul : g*(x*y) ∣ 4*ρ+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [show g*(g*(x*y))=(4*j-1)*(4*k-1) by rw [hx,hy];ring, ← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul_left g (Nat.lcm_dvd hs ht)
  obtain ⟨m,hm⟩ := hmul
  have hm0 := Nat.pos_of_mul_pos_left (show 0 < g*(x*y)*m by omega)
  have he : x^2+y^2+4*a=(2+4*a*(g*m))*x*y := by
    rw [hxy] at hm ⊢
    linear_combination 16*ha + 4*a*hm
  obtain ⟨h1,h2⟩ := root_class ha0 (by positivity) hx0 (by omega) (by omega) he
  have hg1 : g=1 := Nat.dvd_one.mp ⟨m,h1.symm⟩
  rw [hg1,one_mul] at hx
  omega

/-- A single Type I divisor has a unique marked index at fixed M. -/
theorem Marked.unique (h : Marked M j ρ) (h' : Marked M k ρ)
    (hj : 0 < j) (hk : 0 < k) : j=k := by
  rcases lt_trichotomy j k with hlt|he|hgt
  · exact (no_double_label hj hlt (h.product hj) (h'.product hk)
      (shared_square h.1 h'.1)).elim
  · exact he
  · exact (no_double_label hk hgt (h'.product hk) (h.product hj)
      (shared_square h'.1 h.1)).elim

end ESC.Exchange
