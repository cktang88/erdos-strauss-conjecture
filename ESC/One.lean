module

public import ESC.Inverse

@[expose] public section

/-! The a = 1 family of Elsholtz--Tao, Remark 2.5, and adjustable
limits for finding this family by three divisor searches. -/

namespace ESC.One

open Inverse

variable {p u r t g U R T : ℕ}

def UnitHit (p : ℕ) : Prop :=
  ∃ g r t, 0 < g ∧ 2*g < p ∧ Data p g r t 1

def Family (p u r t : ℕ) : Prop :=
  0 < u ∧ r%4 = 3 ∧ t%4 = 3 ∧ p+u+r = u*r*t

theorem UnitHit.sol (hp : 0 < p) (h : UnitHit p) : Sol p := by
  obtain ⟨g,r,t,hg,hb,hf⟩ := h
  exact Hit.sol hp ⟨g,r,t,1,hg,hb,hf,Or.inl (one_dvd _)⟩

theorem Family.hit (h : Family p u r t) : UnitHit p := by
  obtain ⟨hu,hr,ht,he⟩ := h
  have hm : (r*t)%4 = 1 := by rw [Nat.mul_mod,hr,ht]
  let g := r*t/4
  have hg : r*t = 4*g+1 := by unfold g; omega
  have h1 := Nat.mul_le_mul_left r (show 3 ≤ t by omega)
  have h2 := Nat.mul_le_mul_right t (show 3 ≤ r by omega)
  have h3 : p+r = 4*g*u := by
    linarith only [he,congrArg (u * ·) hg]
  have h4 := Nat.le_mul_of_pos_right (4*g) hu
  exact ⟨g,r,t,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,⟨u,by omega⟩⟩

theorem iff_family (hp : p%4 = 1) :
    UnitHit p ↔ ∃ u r t, Family p u r t := by
  constructor
  · rintro ⟨g,r,t,_,_,_,_,_,_,he,⟨u,hu⟩⟩
    have h4 : 4 ∣ r+p := ⟨g*u,by rw [hu]; ring⟩
    have hr : r%4 = 3 := by omega
    have hm : (r*t)%4 = 1 := by omega
    rw [Nat.mul_mod,hr] at hm
    refine ⟨u,r,t,Nat.pos_of_mul_pos_left (show 0 < 4*g*u by omega),hr,by omega,?_⟩
    linarith only [hu,congrArg (u * ·) he]
  · rintro ⟨u,r,t,h⟩
    exact h.hit

/-- The three limits are exclusive. Each row requires factoring one
linear form per index. -/
def Rows (p U R T : ℕ) : Prop :=
  (∃ u r, 0 < u ∧ u < p ∧ u < U ∧ r ∣ p+u ∧ 4*u ∣ p+r) ∨
  (∃ r g, r%4 = 3 ∧ r < R ∧ 4*g ∣ p+r ∧ r ∣ 4*g+1) ∨
  (∃ t v, t%4 = 3 ∧ t < T ∧ 4*v ∣ t*p+1 ∧ t ∣ v+1)

private theorem of_factor (hp : p%4 = 1) (hu : 0 < u)
    (he : p+r = 4*g*u) (hd : r ∣ 4*g+1) : UnitHit p := by
  obtain ⟨t,ht⟩ := hd
  have h4 : 4 ∣ p+r := ⟨g*u,by rw [he]; ring⟩
  have hr : r%4 = 3 := by omega
  have hm : (r*t)%4 = 1 := by omega
  rw [Nat.mul_mod,hr] at hm
  apply Family.hit (u:=u) (r:=r) (t:=t)
  exact ⟨hu,hr,by omega,by linarith only [he,congrArg (u * ·) ht]⟩

theorem Rows.hit (hp : p.Prime) (ho : p%4 = 1) (h : Rows p U R T) : UnitHit p := by
  rcases h with ⟨u,r,hu,hup,_,hd,g,hg⟩ | ⟨r,g,_,_,⟨u,he⟩,hd⟩ | ⟨t,v,_,_,⟨g,he⟩,⟨u,hu⟩⟩
  · have hc : u.Coprime r := by
      apply Nat.Coprime.of_dvd_right hd
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_of_lt_prime hu.ne' hup hp).symm
    apply of_factor (g:=g) ho hu (r:=r) (by rw [hg]; ring)
    apply hc.symm.dvd_of_dvd_mul_left
    rw [show u*(4*g+1) = p+u+r by linarith only [hg]]
    exact Nat.dvd_add hd (dvd_refl _)
  · exact of_factor ho (Nat.pos_of_mul_pos_left (show 0 < 4*g*u by omega)) he hd
  · have h : t*(4*g*u) = t*p + (4*g+1) := by
      linarith only [he,congrArg (4*g * ·) hu]
    have hle : p ≤ 4*g*u := by
      by_contra! hlt
      have := Nat.mul_le_mul_left t hlt.le
      omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
    exact of_factor ho (Nat.pos_of_mul_pos_left (show 0 < t*u by omega)) hr.symm
      ⟨t,by linarith only [h,congrArg (t * ·) hr]⟩

theorem Family.rows (h : Family p u r t) (hU : 0 < U)
    (hb : p+U+R < U*R*T) : Rows p U R T := by
  obtain ⟨hu,hr,ht,he⟩ := h
  have hm : (r*t)%4 = 1 := by rw [Nat.mul_mod,hr,ht]
  let g := r*t/4
  have hg : r*t = 4*g+1 := by unfold g; omega
  have hs : p+r = 4*g*u := by linarith only [he,congrArg (u * ·) hg]
  by_cases h1 : u < U
  · have h2 := Nat.mul_le_mul_left (u*r) (show 3 ≤ t by omega)
    have h3 := Nat.le_mul_of_pos_left r hu
    have h4 := Nat.mul_le_mul_left u (show 3 ≤ r by omega)
    refine Or.inl ⟨u,r,hu,by omega,h1,?_,g,by rw [hs];ring⟩
    apply (Nat.dvd_add_left (dvd_refl r)).mp
    exact ⟨u*t,by linarith only [he]⟩
  by_cases h2 : r < R
  · exact Or.inr (.inl ⟨r,g,hr,h2,⟨u,hs⟩,⟨t,hg.symm⟩⟩)
  have h3 : t < T := by
    by_contra! ht'
    have ha := Nat.mul_le_mul_left (U*R) ht'
    have h1' : 1 ≤ U*t := Nat.mul_pos hU (by omega)
    have h2' : 1 ≤ r*t := Nat.mul_pos (by omega) (by omega)
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h1)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h2)
    have he' : u*r*t = U*R*t + j*(U*t) + i*(r*t) := by rw [hi, hj];ring
    have := Nat.le_mul_of_pos_right j h1'
    have := Nat.le_mul_of_pos_right i h2'
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ u*t from Nat.mul_pos hu (by omega))
  exact Or.inr (.inr ⟨t,v,ht,h3,⟨g,by
    linarith only [congrArg (t * ·) hs,hg,congrArg (4*g * ·) hv]⟩,⟨u,by rw [mul_comm,hv]⟩⟩)

theorem iff_rows (hp : p.Prime) (ho : p%4 = 1) (hU : 0 < U)
    (hb : p+U+R < U*R*T) : UnitHit p ↔ Rows p U R T := by
  refine ⟨fun h => ?_,Rows.hit hp ho⟩
  obtain ⟨u,r,t,hf⟩ := (iff_family ho).mp h
  exact hf.rows hU hb

end ESC.One
