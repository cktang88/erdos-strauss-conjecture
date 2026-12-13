module

public import ESC.PrimeBound

@[expose] public section

/-! The separation of the two linked offsets gives a strict saving
in the prime-factor cutoff. No transcendence result is assumed. -/
namespace ESC.Periods
open ESC.Leaves ESC.Unitary

variable {p t s a d v r q m j h w : ℕ}

/-- In the square identities keep the gap between the two offsets. -/
theorem gap (hr : Root p t a d) (he : p*t+1 = 4*d*a*v)
    (hst : t*s = 4*d*a^2+1) (hw : t+w+1 ≤ s) (hw' : w ≤ t) :
    4*d*(t+w)*v^2 < t*p^2 := by
  have ht : 3 ≤ t := by have := hr.residue;omega
  have hp : 3*t < p := by
    nlinarith only [hr.bound,Nat.mul_le_mul_right (t^2) hr.lower]
  have hs : (t^2+1)*(t+w) ≤ t*(4*d*a^2) := by
    have h1 := Nat.mul_le_mul_left (t*t) hw
    have h2 := Nat.mul_le_mul_left t ht
    linarith only [h1,h2,hw',congrArg (t * ·) hst]
  have ha := hr.nonunit
  have hd := hr.lower
  apply Nat.lt_of_mul_lt_mul_left (a:=4*d*a^2)
  calc
    _ = (p*t+1)^2*(t+w) := by rw [he];ring
    _ < ((t^2+1)*p^2)*(t+w) := by
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      nlinarith only [ht,hp]
    _ = (t^2+1)*(t+w)*p^2 := by ring
    _ ≤ t*(4*d*a^2)*p^2 := Nat.mul_le_mul_right _ hs
    _ = _ := by ring

/-- The multiplier d cannot absorb the improvement even at t=19. -/
theorem multiplier (ht : 19 ≤ t) (hr : Root p t a d)
    (he : p*t+1 = 4*d*a*v) : 50*d < 7*p := by
  have hd := hr.lower
  have ha := hr.nonunit
  by_contra! h
  have hle : a ≤ 3 := by
    have hh := hr.product
    by_contra! h4
    have := Nat.mul_le_mul_right d (show 8 ≤ 2*a by omega)
    omega
  have hv := Nat.le_of_dvd (by omega : 0 < a+v) ((root_iff he).mp hr.congruence)
  have H := Nat.mul_le_mul_right t h
  have h19 := Nat.mul_le_mul_left d ht
  have hprod := Nat.mul_le_mul_left d hv
  interval_cases a <;> linarith only [hd,he,H,h19,hprod]

def Cut (p t : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → 4*r ∣ p*t+1 → 44*(t+3)*r^2 < t*p^2

theorem small (ht : 19 ≤ t) (hh : HitAt p t) : Cut p t := by
  obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
  obtain ⟨s,hlt,hst⟩ := hr.other
  have hs : s%4 = 3 := by
    have h4 : (t*s)%4 = 1 := by
      have : 4 ∣ 4*d*a^2 := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
      omega
    rw [Nat.mul_mod,hr.residue] at h4
    omega
  have hd : 44*(t+3)*d^2 < t*p^2 := by
    have hh := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (multiplier ht hr he) (by decide : 2 ≠ 0)) (show 0 < t by omega)
    linarith only [hh,Nat.mul_le_mul_right (d^2) ht, Nat.zero_le (d^2)]
  have hv : 44*(t+3)*v^2 < t*p^2 := by
    have h0 := hr.residue
    have h1 := gap (w:=3) hr he hst (by omega) (by omega)
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hr.lower))) h1
  intro r hpr hdiv
  rw [he, mul_assoc 4 d a, mul_assoc 4 (d*a) v] at hdiv
  have hr' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdiv
  have aux (z : ℕ) (h : r ≤ z) (hz : 44*(t+3)*z^2 < t*p^2) : 44*(t+3)*r^2 < t*p^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) hz
  rcases hpr.dvd_mul.mp hr' with hda|hvr
  · rcases hpr.dvd_mul.mp hda with hrd|hra
    · exact aux d (Nat.le_of_dvd (by have := hr.lower;omega) hrd) hd
    · exact aux v ((Nat.le_of_dvd (by have := hr.nonunit;omega) hra).trans hav.le) hv
  · exact aux v (Nat.le_of_dvd (by omega) hvr) hv

theorem cofactor (eq : p*t+1 = 4*q*m)
    (hs : Cut p (t+4*q*j)) (hr : r.Prime) (he : m+p*j = r*h) :
    44*(t+4*q*j+3)*j^2 < (t+4*q*j)*h^2 := by
  have hd : 4*r ∣ p*(t+4*q*j)+1 := ⟨q*h, by rw [SecondPrime.row eq,he]; ring⟩
  have hl := hs r hr hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  have hh : 0 < h := Nat.pos_of_mul_pos_left (show 0 < r*h by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=p^2)
  calc
    _ = 44*(t+4*q*j+3)*(p*j)^2 := by ring
    _ ≤ 44*(t+4*q*j+3)*(r*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 44*(t+4*q*j+3)*r^2*h^2 := by ring
    _ < (t+4*q*j)*p^2*h^2 := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = _ := by ring

theorem even_last (hp : p%8 = 1) (ht : t%4 = 3)
    (hst : t*(t+4) = 4*11*a^2+1) (he : p*t+1 = 4*11*a*v) : 2 ∣ v := by
  have hx : t%8 = 7 ∧ a%2 = 1 := by
    have hm := congrArg (· % 16) hst
    rw [Nat.mul_mod, Nat.add_mod t 4, Nat.add_mod (4*11*a^2), Nat.mul_mod (4*11),
      Nat.pow_mod] at hm
    have hu : t%16 = 3 ∨ t%16 = 7 ∨ t%16 = 11 ∨ t%16 = 15 := by omega
    have ha : a%16 ≤ 15 := by omega
    rcases hu with h|h|h|h <;> rw [h] at hm <;> interval_cases ha0 : a%16 <;> norm_num at hm <;> omega
  have hm := congrArg (· % 8) he
  rw [Nat.add_mod,Nat.mul_mod,hp,hx.1,Nat.mul_mod (4*11*a),Nat.mul_mod (4*11)] at hm
  have ha : a%8 = 1 ∨ a%8 = 3 ∨ a%8 = 5 ∨ a%8 = 7 := by omega
  rcases ha with h|h|h|h <;> rw [h] at hm <;> norm_num at hm <;> omega

/-- For a Mordell input and t≥44 even the smallest possible gap cannot
leave an odd prime as the entire larger factor at multiplier 11. -/
theorem small7 (ht : 44 ≤ t) (hp : p%8 = 1) (hh : HitAt p t)
    (hpr : r.Prime) (hrd : 4*r ∣ p*t+1) : 44*(t+7)*r^2 < t*p^2 := by
  obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
  obtain ⟨s,hlt,hst⟩ := hr.other
  have hs : s%4 = 3 := by
    have h4 : (t*s)%4 = 1 := by
      have : 4 ∣ 4*d*a^2 := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
      omega
    rw [Nat.mul_mod,hr.residue] at h4
    omega
  have hl := hr.lower
  have hn := hr.nonunit
  rw [he, mul_assoc 4 d a, mul_assoc 4 (d*a) v] at hrd
  have hdv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hrd
  have aux (h : 50*r < 7*p) : 44*(t+7)*r^2 < t*p^2 := by
    have hh := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) (show 0 < t by omega)
    linarith only [hh,Nat.mul_le_mul_right (r^2) ht,Nat.zero_le (r^2)]
  rcases hpr.dvd_mul.mp hdv with hda|hvr
  · apply aux
    rcases hpr.dvd_mul.mp hda with hd|ha
    · have := multiplier (by omega) hr he
      have := Nat.le_of_dvd (by omega : 0 < d) hd
      omega
    · have := Nat.le_of_dvd (by omega : 0 < a) ha
      have := Nat.mul_le_mul_left (2*a) hl
      have := hr.product
      omega
  have ht4 := hr.residue
  have hv := Nat.le_of_dvd (by omega : 0 < v) hvr
  by_cases h8 : t+8 ≤ s
  · have h0 := gap (w:=7) hr he hst (by omega) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hl))
      (Nat.pow_le_pow_left hv 2)) h0
  have h0 := gap (w:=3) hr he hst (by omega) (by omega)
  by_cases h11 : d = 11
  · subst d
    have h2 := even_last hp ht4 (by rwa [show t+4=s by omega]) he
    obtain ⟨k,hk⟩ := h2
    have hv2 : 2*r ≤ v := by
      rw [hk] at hvr
      rcases hpr.dvd_mul.mp hvr with hr2|hrk
      · have := Nat.le_of_dvd (by decide : 0<2) hr2
        omega
      · have := Nat.le_of_dvd (by omega : 0<k) hrk
        omega
    have hh := Nat.mul_le_mul_left (44*(t+3)) (Nat.pow_le_pow_left hv2 2)
    linarith only [hh,h0,Nat.mul_le_mul_right (r^2) ht,Nat.zero_le (r^2)]
  · have h1 : 44*(t+7) ≤ 4*d*(t+3) := by
      have := Nat.mul_le_mul_right (t+3) (show 12 ≤ d by omega)
      linarith
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hv 2)) h0

end ESC.Periods
