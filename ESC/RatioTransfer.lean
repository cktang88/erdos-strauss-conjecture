module

public import ESC.Numerator

@[expose] public section

/-! Keep the same offset while changing the numerator and the ratio of the last two terms. -/
namespace ESC.RatioTransfer

variable {p r k t a b s A E F w α β : ℕ}

/-- A ratio and its scale produce the three denominators directly. -/
theorem read (hp : 0 < p) (hr : 0 < r)
    (row : p+t=α*r) (prod : p*r=a*b*s) (hit : t ∣ a+b) :
    let h := s*((a+b)/t)
    0 < h*a ∧ 0 < h*b ∧ α*r*(h*a)*(h*b)=p*(r*(h*a)+r*(h*b)+(h*a)*(h*b)) := by
  have hab : 0 < a*b*s := prod ▸ Nat.mul_pos hp hr
  have h₀ := Nat.pos_of_mul_pos_right hab
  have ha := Nat.pos_of_mul_pos_right h₀
  have hb := Nat.pos_of_mul_pos_left h₀
  have hs := Nat.pos_of_mul_pos_left hab
  have eq := Nat.mul_div_cancel' hit
  have hq := Nat.pos_of_mul_pos_left (show 0 < t*((a+b)/t) by rw [eq]; omega)
  let h := s*((a+b)/t)
  have pos : 0 < h := Nat.mul_pos hs hq
  have balance : t*h*a*b = p*r*(a+b) := by
    rw [prod]
    unfold h
    linear_combination a*b*s*eq
  refine ⟨Nat.mul_pos pos ha,Nat.mul_pos pos hb,?_⟩
  rw [←row]
  change (p+t)*(h*a)*(h*b)=p*(r*(h*a)+r*(h*b)+(h*a)*(h*b))
  linear_combination h*balance

/-- Strip E from the first coordinate and apply F to the second. -/
theorem move (hp : 0 < p) (ht : 0 < t)
    (row : p+t=α*r) (target : p+t=β*k) (prod : p*r=(E*A)*b*s)
    (hit : t ∣ E*A+b) (inv : E*F ≡ 1 [MOD t]) (scale : α*E*s=β*F*w) :
    p*k=A*(b*F)*w ∧ t ∣ A+b*F := by
  have pos := Nat.pos_of_mul_pos_right (show 0 < β*k by omega)
  refine ⟨Nat.eq_of_mul_eq_mul_left pos ?_,?_⟩
  · calc
      β*(p*k) = p*(α*r) := by rw [←row,target]; ring
      _ = α*((E*A)*b*s) := by rw [←prod]; ring
      _ = β*(A*(b*F)*w) := by linear_combination A*b*scale
  · have h := Nat.modEq_zero_iff_dvd.mpr hit
    have hh := h.mul_right F
    rw [zero_mul,show (E*A+b)*F=E*F*A+b*F by ring] at hh
    have m := (inv.mul_right A).add_right (b*F)
    rw [one_mul] at m
    exact Nat.modEq_zero_iff_dvd.mp (m.symm.trans hh)

theorem solve (hp : 0 < p) (ht : 0 < t)
    (row : p+t=α*r) (target : p+t=β*k) (prod : p*r=(E*A)*b*s)
    (hit : t ∣ E*A+b) (inv : E*F ≡ 1 [MOD t]) (scale : α*E*s=β*F*w) :
    Numerator.Three β p := by
  obtain ⟨h₁,h₂⟩ := move hp ht row target prod hit inv scale
  have hk := Nat.pos_of_mul_pos_left (show 0 < β*k by omega)
  exact ⟨k,_,_,hk,read hp hk target h₁ h₂⟩

/-- Build the numerator-three input as well. The two residue equations do not involve p. -/
theorem family {L B D : ℕ} (hp : 0 < p) (ht : 0 < t)
    (inv : 12*L ≡ 1 [MOD t]) (hs : t ∣ B^2*D+4)
    (row : p+t = 12*L*A*B*D) : Sol p := by
  have step : p ≡ A*B*D [MOD t] := by
    have h := ((inv.mul_right A).mul_right B).mul_right D
    rw [← row, one_mul] at h
    simpa [Nat.ModEq] using h
  have hit : t ∣ 4*A+B*p := by
    have h := (step.mul_left B).add_left (4*A)
    rw [show 4*A+B*(A*B*D)=A*(B^2*D+4) by ring] at h
    exact Nat.modEq_zero_iff_dvd.mp
      (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hs A)))
  apply solve (α:=3) (β:=4) (r:=4*L*A*B*D) (k:=3*L*A*B*D) (t:=t)
    (A:=A) (b:=B*p) (E:=4) (F:=3*L) (s:=L*D) (w:=D) hp ht
  · rw [row]; ring
  · rw [row]; ring
  · ring
  · exact hit
  · rwa [show 4*(3*L)=12*L by ring]
  · ring

/-- The example from the positive four-term obstruction, starting at numerator three. -/
theorem escape : Sol 322030801 := by
  exact family (A:=33503) (B:=3) (D:=89) (t:=35) (L:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end ESC.RatioTransfer
