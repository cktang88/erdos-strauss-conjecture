module

public import ESC.RemainderPair
public import ESC.Negative

@[expose] public section

/-! Exact Type II exclusions attached to the right list of RemainderPair. -/
namespace ESC.FareyPath

variable {M p b t R A L a c k : ℕ}

/-- The first two right lifts have numerators R and R+b.
Restricting the determinant by b fixes the orientation. -/
def UnitEdge (p : ℕ) : Prop :=
  ∃ b t R, 0 < t ∧ t ≤ b ∧ 0 < R ∧ R ≤ 2*b ∧ R ∣ b+t ∧
    ∃ B, p+R = B*b ∧ 4*t ∣ B

/-- On any right lift, even beyond the first two, a suitable unit fraction
forces QuickII. -/
theorem quick (hp : (4*M+1).Prime) (hm : M%3=0) (ht : 0 < t)
    (hr : 4*M+1+R = A*b) (hd : 4*t ∣ A) (h : R ∣ b+t) :
    QuickII M := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨u,hu⟩ := h
  have hu0 := Nat.pos_of_mul_pos_left (show 0 < R*u by omega)
  have ha : 0 < A := Nat.pos_of_mul_pos_right (show 0 < A*b by omega)
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show A*u ≠ 0 by positivity)
  change A*u=s+1 at hs
  exact quick_of_linear hp hm ht hu0 (s:=s) (v:=b) (d:=d)
    (by linear_combination u*hr + hu + b*hs)
    (by rw [← hs,hd]; ring)

private theorem ordered (hx : 0 < t) (hb : t ≤ b)
    (he : p+R = 4*(b*t)*k) (hd : R ∣ b+t) : UnitEdge p := by
  have hR := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hRb := Nat.le_of_dvd (by positivity) hd
  exact ⟨b,t,R,hx,hb,hR,by omega,hd,4*t*k,by rw [he];ring,Nat.dvd_mul_right ..⟩

theorem exact (hp : (4*M+1).Prime) (hm : Mordell (4*M+1)) :
    QuickII M ↔ UnitEdge (4*M+1) := by
  constructor
  · intro h
    obtain ⟨R,q,u,v,d,_,_,P,he⟩ := Negative.of_quick hp hm h
    have hv := Nat.mul_pos P.prime.pos P.right
    rcases le_total u (q*v) with h1 | h1
    · exact ordered P.left h1 (R:=R) (k:=d) (by rw [he];ring) (by rw [add_comm];exact P.target)
    · exact ordered hv h1 (R:=R) (k:=d) (by rw [he];ring) P.target
  · rintro ⟨b,t,R,ht,_,_,_,hh,B,hr,hd⟩
    exact quick hp (by simp [Mordell] at hm; omega) ht hr hd hh

/-- The lift in the exact test is one of the two indicated quotient buckets. -/
theorem lifts (hb : 0 < b) (hr : p+R = A*b) (hR : 0 < R) (h2 : R ≤ 2*b) :
    A=p/b+1 ∨ A=p/b+2 := by
  have he := Nat.div_add_mod p b
  rw [mul_comm b] at he
  have hl := Nat.mod_lt p hb
  have h1 : p/b < A := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    rw [← hr]
    omega
  have h3 : A < p/b+3 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    rw [← hr,add_mul]
    omega
  omega

/-- Exact position of the unit fraction 1/u determined by the right lift. -/
theorem inside {u : ℕ} (he : a*R=b*L+c) (hu : b+t=R*u)
    (hr : 0 < R) : L*u < a ↔ L*t < c := by
  rw [← Nat.mul_lt_mul_left hr]
  rw [show R*(L*u)=b*L+L*t by rw [show R*(L*u)=(R*u)*L by ring,← hu];ring,
    mul_comm R a,he]
  omega

end ESC.FareyPath
