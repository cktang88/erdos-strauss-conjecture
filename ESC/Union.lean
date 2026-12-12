module

public import ESC.GlobalII
public import ESC.Mordell

@[expose] public section

/-!
# A supplied prime from a different Type II form

The denominator built from index i has a hit for a supplied prime from
index j exactly when a congruence independent of p holds.
-/

namespace ESC.Union

variable {p d i j b z t q : ℕ}

/-- Consume one copy of q from the prescribed denominator. -/
def Target (p t x q : ℕ) : Prop :=
  q ∣ x ∧ ∃ u v : ℕ, u ∣ p*x/q ∧ v ∣ p*x/q ∧ t ∣ u+q*v

theorem Target.complete {x : ℕ} (hp : 0 < p) (hx : p+t = 4*x)
    (hit : Target p t x q) : AtOffset p t := by
  obtain ⟨hq,u,v,hu,hv,h⟩ := hit
  have hw : q ∣ p*x := dvd_mul_of_dvd_right hq _
  exact atOffset_of_pair hp hx (hu.trans (Nat.div_dvd_of_dvd hw))
    ((Nat.dvd_div_iff_mul_dvd hw).mp hv) h

/-- The fixed denominator attached to a successful form is d*i*V. -/
theorem coordinates (hd : 0 < d) (hi : 0 < i) (hb : 0 < b) (hip : 2*i < p)
    (hz : z+1 = 4*d*i*b) (ht : p+4*d*i^2 = z*t) :
    t < p ∧ ∃ V : ℕ, i+V = b*t ∧ b*p+i = z*V ∧ p+t = 4*(d*i*V) := by
  have hz3 : 3 ≤ z := by
    rw [show 4*d*i*b = 4*(d*i*b) by ring] at hz
    have : 0 < d*i*b := by positivity
    omega
  have h1 : p+4*d*i^2 ≤ p+(z+1)*i := by
    rw [hz, pow_two, ← mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right i (Nat.le_mul_of_pos_right (4*d*i) hb)) p
  have h2 : t < p := by
    have h3 := Nat.mul_lt_mul_of_pos_left hip (show 0 < z+1 by omega)
    have h4 := Nat.mul_le_mul_right p hz3
    exact lt_of_mul_lt_mul_left' (show z*t < z*p by linarith)
  have h3 : p+t = 4*d*i*(b*t) - 4*d*i*i := by
    have : p+t+4*d*i*i = 4*d*i*(b*t) := by
      linarith only [ht, congrArg (· * t) hz]
    omega
  have hi' : i ≤ b*t := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*d*i) h.le
    omega
  obtain ⟨V,hV⟩ := Nat.exists_eq_add_of_le hi'
  refine ⟨h2,V,hV.symm,?_,?_⟩
  · linarith only [congrArg (b * ·) ht,congrArg (z * ·) hV,congrArg (· * i) hz]
  · linarith only [ht,congrArg (· * t) hz,congrArg (4*d*i * ·) hV]

/-- The full target at this denominator is equivalent to one cross-index
congruence, including the requirement that q divide the denominator. -/
theorem cross (hp : p.Prime) (hd : 0 < d) (hi : 0 < i) (hb : 0 < b)
    (hip : 2*i < p) (hz : z+1 = 4*d*i*b) (ht : p+4*d*i^2 = z*t)
    (hq : q.Prime) (hq4 : 4 < q) (hdq : d < q) (hdp : d < p)
    (hij : i ≠ j) (hs : i+j < q) (hj : q ∣ p+4*d*j^2) :
    t < p ∧ ∃ x, p+t = 4*x ∧
      (Target p t x q ↔ i ≡ 4*d*b*j^2 [MOD q]) := by
  obtain ⟨htp,V,hV,hpV,hx⟩ := coordinates hd hi hb hip hz ht
  have hqz : ¬ q ∣ z := by
    intro h
    have hqi : q ∣ p+4*d*i^2 := ht.symm ▸ dvd_mul_of_dvd_left h t
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact GlobalII.disjoint hp hd hdp hq hq4 hlt hs hqi hj
    · exact GlobalII.disjoint hp hd hdp hq hq4 hlt (by omega) hj hqi
  have modV : i ≡ 4*d*b*j^2 [MOD q] ↔ q ∣ V := by
    have hm : q ∣ b*p+4*d*b*j^2 := by
      rw [show b*p+4*d*b*j^2 = b*(p+4*d*j^2) by ring]
      exact dvd_mul_of_dvd_right hj _
    constructor
    · intro h
      have h' := (h.add_left (b*p)).dvd_iff (dvd_refl q)
      rw [hpV] at h'
      exact (hq.dvd_mul.mp (h'.mpr hm)).resolve_left hqz
    · intro h
      apply Nat.ModEq.add_left_cancel' (b*p)
      rw [hpV]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h z)).trans
        (Nat.modEq_zero_iff_dvd.mpr hm).symm
  refine ⟨htp,d*i*V,hx,?_⟩
  rw [modV]
  constructor
  · intro h
    exact (hq.dvd_mul.mp h.1).resolve_left fun hd' =>
      (hq.dvd_mul.mp hd').elim (Nat.not_dvd_of_pos_of_lt hd hdq)
        (Nat.not_dvd_of_pos_of_lt hi (by omega))
  · rintro ⟨w,rfl⟩
    refine ⟨dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _, i,w,?_,?_,⟨b,by rw [hV,mul_comm]⟩⟩
    · rw [show p*(d*i*(q*w)) = p*d*w*i*q by ring,Nat.mul_div_cancel _ hq.pos]
      exact Nat.dvd_mul_left _ _
    · rw [show p*(d*i*(q*w)) = p*d*i*w*q by ring,Nat.mul_div_cancel _ hq.pos]
      exact Nat.dvd_mul_left _ _

/-- A progression making index 3 supply a target at the denominator from
index 1. No primality assumption on the quotient of the form is needed. -/
theorem progression {k : ℕ} (hp : p.Prime) (he : p = 26992561 + 31388280*k) :
    ∃ t x, t < p ∧ p+t = 4*x ∧ Target p t x 79 ∧ AtOffset p t := by
  have hn : 43 ∣ p+4*11*1^2 := by omega
  obtain ⟨t,ht⟩ := hn
  obtain ⟨htp,x,hx,iff⟩ := cross (d := 11) (i := 1) (j := 3)
    (b := 1) (z := 43) (q := 79) hp (by decide) (by decide) (by decide)
    (by omega) (by decide) ht (by norm_num) (by decide) (by decide) (by omega)
    (by decide) (by decide) (by omega)
  have hit := iff.mpr (by decide)
  exact ⟨t,x,htp,hx,hit,hit.complete hp.pos hx⟩

end ESC.Union
