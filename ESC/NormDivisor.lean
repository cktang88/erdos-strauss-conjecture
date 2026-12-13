module

public import ESC.Dedekind

@[expose] public section

/-! A divisor criterion with no size test on either factor of the norm.
The target residue is invariant under complementation. -/

namespace ESC.NormDivisor

open scoped NumberTheorySymbols
open ESC.Unitary ESC.Leaves

variable {p d u a v s w t : ℕ}

/-- Either factor in the target class forces the other into it. -/
theorem complement (hc : p.Coprime (4*d*u)) (he : s*w=p^2+4*d*u^2)
    (hs : 4*d*u ∣ s+p) : 4*d*u ∣ w+p := by
  obtain ⟨a,ha⟩ := hs
  apply hc.symm.dvd_of_dvd_mul_left
  have hd : 4*d*u ∣ p*(w+p)+4*d*u*u :=
    ⟨a*w,by linarith only [he,congrArg (· * w) ha]⟩
  exact (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).mp hd

/-- Recover a reciprocal pair without ordering the factors or restricting s. -/
theorem decode (hc : p.Coprime (4*d*u)) (hd : 0 < d) (hu : 0 < u)
    (he : s*w=p^2+4*d*u^2) (hs : s+p=4*d*u*a) (hw : w+p=4*d*u*v) :
    ∃ t, p*t+1=4*d*a*v ∧ a+v=t*u := by
  have hx : 4*d*u*a*v = p*(a+v)+u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*d*u by positivity)
    linarith only [he,congrArg₂ (· * ·) hs hw,congrArg (p * ·) hs,congrArg (p * ·) hw]
  have hpu : u.Coprime p := hc.symm.of_dvd_left (Nat.dvd_mul_left ..)
  have ha : u ∣ a+v := by
    apply hpu.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (dvd_refl u)).mp
    exact ⟨4*d*a*v,by rw [← hx];ring⟩
  obtain ⟨t,ht⟩ := ha
  refine ⟨t,?_,by rwa [mul_comm t]⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  linarith only [hx,congrArg (p * ·) ht]

theorem opposite (hc : p.Coprime (4*d*u)) (hd : 0 < d) (hu : 0 < u)
    (he : s ∣ p^2+4*d*u^2) (hs : 4*d*u ∣ s+p) : ∃ t, Opposite p t := by
  obtain ⟨w,hw⟩ := he
  obtain ⟨v,hv⟩ := complement hc hw.symm hs
  obtain ⟨a,ha⟩ := hs
  obtain ⟨t,ht,hsum⟩ := decode hc hd hu hw.symm ha hv
  exact ⟨t,a,d,v,ht,u,hsum⟩

def Match (p : ℕ) : Prop :=
  ∃ d u s : ℕ, 11 ≤ d ∧ J(d | p) = -1 ∧ 0 < u ∧ 4*d*u < p ∧
    s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p

theorem of_hit (hh : HitAt p t) : Match p := by
  obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
  obtain ⟨s,_,hst⟩ := hr.other
  obtain ⟨u,hu⟩ := (root_iff he).mp hr.congruence
  have ha := hr.nonunit
  have hd := hr.lower
  have ht : 0 < t := by have := hr.residue;omega
  have hu' := Nat.pos_of_mul_pos_left (show 0 < t*u by omega)
  have hx : s+p=4*d*u*a := by
    apply Nat.eq_of_mul_eq_mul_left ht
    linarith only [he,hst,congrArg (4*d*a * ·) hu]
  have hsp : s < p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    have h1 := Nat.mul_le_mul_left (4*d*a) (show a+1 ≤ v by omega)
    linarith only [he,hst,h1,Nat.le_mul_of_pos_right d (show 0 < a by omega),hd]
  refine ⟨d,u,s,hd,hr.sign,hu',?_,?_,a,hx⟩
  · have := Nat.mul_le_mul_left (4*d*u) (show 2 ≤ a by omega)
    omega
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right s (s+2*p))).mpr
  exact ⟨t*(4*d*u^2),by linarith only [congrArg (· ^ 2) hx,congrArg (· * (4*d*u^2)) hst]⟩

/-- No small-offset exception has to be removed for this equivalence. -/
theorem exact (h : Core p) (hn : ¬ First p) : Match p ↔ ∃ t, HitAt p t := by
  constructor
  · rintro ⟨d,u,s,hd,_,hu,hp,he,hs⟩
    have hc := Nat.coprime_of_lt_prime (show 4*d*u ≠ 0 by positivity) hp h.prime
    obtain ⟨t,ht⟩ := opposite hc (by omega) hu he hs
    exact ⟨t,(iff_opposite h hn).mpr ht⟩
  · rintro ⟨t,ht⟩
    exact of_hit ht

theorem conjecture_iff : Conjecture ↔ ∀ p, Core p → ¬ First p → Match p := by
  rw [Unitary.conjecture_iff_remaining]
  exact forall_congr' fun _ => forall_congr' fun hc =>
    forall_congr' fun hn => (exact hc hn).symm

end ESC.NormDivisor
