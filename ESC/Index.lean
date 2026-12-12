module

public import ESC.Inverse

@[expose] public section

/-! A lift along the inverse at an upper index descends to a direct
divisor at a lower index. The inverse itself is unchanged. -/

namespace ESC.Inverse

variable {p g r t c a k : ℕ}

/-- For p/4 < g < p/2, lifting r by a positive multiple of 4g is redundant.
The replacement index G is strictly below p/4. -/
theorem descend_upper (hp : p % 4 = 1) (hlo : p < 4*g) (hhi : 2*g < p)
    (hf : Data p g r t c) (hk : 0 < k) (ha : a ∣ g) (he : a = c+k*t) :
    ∃ G R v : ℕ, 0 < G ∧ 4*G < p ∧ G < g ∧ Data p G R t v ∧
      v ∣ G ∧ v+c = t ∧ R+p = 4*G*(k+1) ∧
      t < 2*v ∧ 4*g*v = p*t+1 ∧ G*a = g*v := by
  obtain ⟨hr,hr',ht,ht',hrt,⟨w,hw⟩⟩ := hf
  have hs : r+p = 4*g := by
    by_cases h : w ≤ 1
    · have hw' : 0 < w := Nat.pos_of_mul_pos_left (show 0 < 4*g*w by omega)
      rwa [show w = 1 by omega,mul_one] at hw
    have := Nat.mul_le_mul_left (4*g) (show 2 ≤ w by omega)
    omega
  have hc : 0 < c := by
    by_contra! hn
    rw [show c = 0 by omega,mul_zero] at hrt
    have := Nat.le_mul_of_pos_right r ht
    omega
  have hc' : 2*c < t := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_right t (show r ≤ 2*g by omega)
    have h₂ := Nat.mul_le_mul_left (2*g) hn
    linarith only [h₁,h₂,hrt]
  let v := t-c
  have hv : v+c = t := by unfold v; omega
  have hpt : p*t+1 = 4*g*v := by
    linarith only [hrt,congrArg (· * t) hs,congrArg (4*g * ·) hv]
  obtain ⟨d,hd⟩ := ha
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < a*d by omega)
  let G := v*d
  have hvG : v ≤ G := Nat.le_mul_of_pos_right v hd'
  have hsum : (k+1)*t = a+v := by rw [add_mul,one_mul]; omega
  have hkey : 4*G*(k+1)*t = p*t+(4*G*v+1) := by
    rw [hd] at hpt
    unfold G
    linarith only [hpt,congrArg (4*(v*d) * ·) hsum]
  have hpR : p < 4*G*(k+1) := by
    by_contra! h
    have := Nat.mul_le_mul_right t h
    omega
  let R := 4*G*(k+1)-p
  have hR : R+p = 4*G*(k+1) := by unfold R; omega
  have hRt : R*t = 4*G*v+1 := by
    linarith only [hkey,congrArg (· * t) hR]
  have hR' : R < 4*G := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right t h
    have h₂ := Nat.mul_le_mul_left (4*G) (show v+1 ≤ t by omega)
    rw [mul_add,mul_one] at h₂
    omega
  have := Nat.mul_le_mul_left (4*G) (show 2 ≤ k+1 by omega)
  exact ⟨G,R,v,by omega,by omega,by omega,
    ⟨by omega,hR',ht,by omega,hRt,⟨k+1,hR⟩⟩,Nat.dvd_mul_right v d,hv,hR,
    by omega,hpt.symm,by unfold G; rw [hd];ring⟩

/-- The direct lower hits with t < 2v come from upper lifts. The ratio
g/a = G/v is preserved, so any lower bound on it transfers unchanged. -/
theorem ascend_direct {G R v : ℕ} (hG : 0 < G) (hlo : 4*G < p)
    (hf : Data p G R t v) (hv : v ∣ G) (htv : t < 2*v) :
    ∃ g r c a k : ℕ, p < 4*g ∧ 2*g < p ∧ Data p g r t c ∧
      0 < k ∧ a ∣ g ∧ a = c+k*t ∧ v+c = t ∧ R+p = 4*G*(k+1) ∧
      4*g*v = p*t+1 ∧ G*a = g*v := by
  have hvt := (quotient_lt hf).2
  obtain ⟨hR,hR',ht,ht',hRt,⟨w,hw⟩⟩ := hf
  have hw' : 2 ≤ w := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*G) (show w ≤ 1 by omega)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ w by omega)
  obtain ⟨d,hd⟩ := hv
  let c := t-v
  have hct : v+c = t := by unfold c; omega
  let a := c+k*t
  have hsum : (k+1)*t = a+v := by unfold a; rw [add_mul,one_mul]; omega
  let g := a*d
  have hga : G*a = g*v := by unfold g; rw [hd];ring
  have hpt : 4*g*v = p*t+1 := by
    linarith only [hga,hRt,congrArg (· * t) hw,congrArg (4*G * ·) hsum]
  have hlo' : p < 4*g := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right v h
    have h₂ := Nat.mul_le_mul_left p hvt.le
    omega
  have hhi : 2*g < p := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (2*v) h
    have h₂ := Nat.mul_le_mul_left p (show t+1 ≤ 2*v by omega)
    linarith only [h₁,h₂,hpt,hG,hlo]
  let r := 4*g-p
  have hr : r+p = 4*g := by unfold r; omega
  have hrt : r*t = 4*g*c+1 := by
    linarith only [hpt,congrArg (· * t) hr,congrArg (4*g * ·) hct]
  exact ⟨g,r,c,a,k,hlo',hhi,
    ⟨by omega,by omega,ht,by omega,hrt,⟨1,by omega⟩⟩,
    by omega,Nat.dvd_mul_right a d,rfl,hct,hw,hpt,hga⟩

end ESC.Inverse
