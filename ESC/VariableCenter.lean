module

public import ESC.Hinge

@[expose] public section

/-! A large prime in the offset index obstructs both divisor rows. -/
namespace ESC.VariableCenter

variable {t k R U v W m n a b : ℕ}

def cap (W U v : ℕ) : ℕ :=
  W*v + W*(2*W*v*(U+v))*(2*W*(U+v))

private theorem small (ht : 0 < t) (e : t*U+v=m*n) (h : t ≤ W*m) :
    n ≤ W*(U+v) := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ ≤ W*m*n := Nat.mul_le_mul_right n h
    _ = W*(t*U+v) := by rw [mul_assoc,← e]
    _ ≤ W*(t*U+t*v) := by gcongr; exact Nat.le_mul_of_pos_left _ ht
    _ = _ := by ring

private theorem ordered (ht : 0 < t) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) (hw : a ≤ W) (hz : b ≤ W)
    (hm : m ∣ t*U+v) (hn : n ∣ t*U+v) (ho : n ≤ m)
    (hs : t ∣ a*m+b*n) : t ≤ cap W U v := by
  obtain ⟨A,e⟩ := hm
  obtain ⟨B,f⟩ := hn
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m*A by omega)
  have hb0 : 0 < B := Nat.pos_of_mul_pos_left (show 0 < n*B by omega)
  have hn0 : 0 < n := Nat.pos_of_mul_pos_right (show 0 < n*B by omega)
  have hab : A ≤ B := Nat.le_of_mul_le_mul_left
    (calc n*A ≤ m*A := by gcongr
          _ = n*B := e.symm.trans f) hn0
  have hm1 : t ≤ 2*W*m := calc
    _ ≤ a*m+b*n := Nat.le_of_dvd (by positivity) hs
    _ ≤ W*m+W*m := by gcongr
    _ = _ := by ring
  have hA := small ht e hm1
  have h1 : t ∣ a*v+b*n*A := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right t (a*U))).mp
    rw [show a*v+b*n*A+t*(a*U)=(a*m+b*n)*A by linear_combination a*e]
    exact dvd_mul_of_dvd_left hs _
  have h2 : t ∣ a*v*B+b*v*A := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right t (b*U*A))).mp
    rw [show a*v*B+b*v*A+t*(b*U*A)=(a*v+b*n*A)*B by linear_combination b*A*f]
    exact dvd_mul_of_dvd_left h1 _
  have hB : t ≤ 2*W*v*B := calc
    _ ≤ a*v*B+b*v*A := Nat.le_of_dvd (by positivity) h2
    _ ≤ W*v*B+W*v*B := by gcongr
    _ = _ := by ring
  have hn1 := small ht (f.trans (mul_comm n B)) hB
  unfold cap
  exact (Nat.le_of_dvd (by positivity) h1).trans (by gcongr)

private theorem split (hR : R.Prime) (he : 4*k*R=t+1)
    (h : a ∣ R*m) : ∃ x c z : ℕ, x ∣ m ∧ 0 < c ∧ c ≤ 4*k ∧ 4*k*a=c*x+t*z := by
  obtain ⟨r,x,hr,hx,rfl⟩ := Nat.dvd_mul.mp h
  have hk := Nat.pos_of_mul_pos_right (show 0 < 4*k*R by omega)
  rcases hR.eq_one_or_self_of_dvd r hr with rfl|rfl
  · exact ⟨x,4*k,0,hx,hk,le_rfl,by ring⟩
  · exact ⟨x,1,x,hx,by decide,hk,by rw [← mul_assoc,he];ring⟩

/-- No primality assumption on the affine cofactor. The divisors can overlap. -/
theorem obstruction (ht : 0 < t) (hv : 0 < v) (hR : R.Prime) (he : 4*k*R=t+1)
    (ha : a ∣ R*(t*U+v)) (hb : b ∣ R*(t*U+v)) (hs : t ∣ a+b) :
    t ≤ cap (4*k) U v := by
  obtain ⟨m,c,y,hm,hc,hw,hy⟩ := split hR he ha
  obtain ⟨n,d,z,hn,hd,hz,hb'⟩ := split hR he hb
  have hh : t ∣ c*m+d*n := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right t (y+z))).mp
    rw [show c*m+d*n+t*(y+z)=4*k*(a+b) by rw [mul_add (4*k) a b,hy,hb'];ring]
    exact dvd_mul_of_dvd_right hs _
  rcases le_total n m with ho|ho
  · exact ordered ht hv hc hd hw hz hm hn ho hh
  · rw [add_comm] at hh
    exact ordered ht hv hd hc hz hw hn hm ho hh

variable {p c : ℕ}

/-- Any common prime R of h and (p-1)/4 is restricted by the two cofactors. -/
theorem reciprocal (ht : 0 < t) (hR : R.Prime) (he : 4*k*R=t+1)
    (hp : p=4*c*R+1) (ha : a ∣ (p*t+1)/4) (hb : b ∣ (p*t+1)/4)
    (hs : t ∣ a+b) : t ≤ cap (4*k) c k := by
  have hk : 0 < k := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (show 0 < 4*k*R by omega))
  have e : p*t+1=4*(R*(t*c+k)) := by rw [hp];linear_combination -he
  rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at ha hb
  exact obstruction ht hk hR he ha hb hs

/-- The full direct row, including p. Clearing k handles k not dividing c. -/
theorem direct (ht : 0 < t) (hR : R.Prime) (he : 4*k*R=t+1)
    (hp : p=4*c*R+1) (ha : a ∣ p*((p+t)/4)) (hb : b ∣ p*((p+t)/4))
    (hs : t ∣ a+b) : t ≤ cap (4*k) ((c+k)*c) ((c+k)^2) := by
  have hk : 0 < k := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (show 0 < 4*k*R by omega))
  have e : p+t=4*(R*(c+k)) := by rw [hp];linear_combination -he
  have f : k*(p*(R*(c+k)))=R*(t*((c+k)*c)+(c+k)^2) := by
    rw [hp]; linear_combination R*(c+k)*c*he
  have h1 := dvd_mul_of_dvd_right ha k
  have h2 := dvd_mul_of_dvd_right hb k
  rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 4),f] at h1 h2
  exact obstruction ht (by positivity) hR he h1 h2 hs

end ESC.VariableCenter
