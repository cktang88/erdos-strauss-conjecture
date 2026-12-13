module

public import ESC.SmallComplement
public import ESC.GlobalII
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! Reassign factors while preserving both the offset and the whole norm.
The trial multiplier need not be prime, or survive the reassignment. -/
namespace ESC.NormReroute
open scoped NumberTheorySymbols
variable {p K D s q W v l : ℕ}

def Route (p s D : ℕ) : Prop :=
  ∃ q W v r : ℕ, q.Prime ∧ J(q | p) = -1 ∧ p+s=4*q*W ∧
    D=q*v ∧ W^2=r*v ∧ s ∣ 4*q*r+1

/-- An exact test for the existence of *some* negative prime on this norm.
The squarefree part of D gives the prime and divides both D and K²/D. -/
theorem criterion (hp : p.Prime) (hm : p%4=1) (hs : 0 < s) (hl : s < p)
    (row : p+s=4*K) :
    Route p s D ↔ D ∣ K^2 ∧ s ∣ p^2+4*D := by
  have hc : s.Coprime (4*K) := by
    rw [← row,add_comm p,Nat.coprime_self_add_right]
    exact (Nat.coprime_of_lt_prime hs.ne' hl hp).symm
  have identity (R : ℕ) (he : K^2=D*R) :
      4*D*(4*R+1) = p^2+4*D+s*(2*p+s) := by
    rw [show 4*D*(4*R+1)=16*(D*R)+4*D by ring,←he]
    linear_combination (p+s+4*K)*row.symm
  constructor
  · rintro ⟨q,W,v,r,_,_,hw,rfl,hwr,hd⟩
    have hk : K=q*W := by rw [mul_assoc] at hw;omega
    have he : K^2=q*v*(q*r) := by rw [hk,mul_pow,hwr];ring
    refine ⟨⟨q*r,he⟩,?_⟩
    apply (Nat.dvd_add_left (Nat.dvd_mul_right s (2*p+s))).mp
    rw [←identity _ he]
    rw [mul_assoc] at hd
    exact dvd_mul_of_dvd_right hd _
  rintro ⟨hD,hn⟩
  have hK : 0 < K := by omega
  have hdpos := Nat.pos_of_dvd_of_pos hD (by positivity)
  obtain ⟨a,d,rfl,hsq⟩ := exists_sq_mul_squarefree D
  have ha : 0 < a := by by_contra! e; simp [show a=0 by omega] at hdpos
  have hd : 0 < d := Nat.pos_of_mul_pos_left hdpos
  obtain ⟨b,hb⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ((Nat.dvd_mul_right (a^2) d).trans hD)
  have db : d ∣ b^2 := by
    rw [hb,mul_pow] at hD
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < a^2) hD
  obtain ⟨w,hw⟩ := hsq.isRadical 2 b db
  have he : K^2=a^2*d*(w^2*d) := by rw [hb,hw];ring
  have hco : s.Coprime (4*(a^2*d)) :=
    (hc.pow_right 2).of_dvd_right (by rw [mul_pow];exact Nat.mul_dvd_mul (by decide : 4 ∣ 4^2) hD)
  have hr : s ∣ 4*w^2*d+1 := by
    apply hco.dvd_of_dvd_mul_left
    rw [mul_assoc 4 (w^2),identity _ he]
    exact dvd_add hn (Nat.dvd_mul_right ..)
  have ht : 4*d ∣ s+p := ⟨a*w,by rw [add_comm s,row,hb,hw];ring⟩
  obtain ⟨e,he'⟩ := (show s ∣ 4*w^2*d+1 from hr)
  obtain ⟨q,hq,⟨z,hz⟩,hnq⟩ := GlobalII.negative_prime hd (typeI_sign hm hd ht he'.symm)
  refine ⟨q,a*z*w,a^2*z,w^2*z,hq,hnq,?_,?_,?_,?_⟩
  · rw [row,hb,hw,hz];ring
  · rw [hz]; ring
  · ring
  · rw [hz] at hr
    convert hr using 1
    ring

theorem solution (hp : p.Prime) (hs : 0 < s) (hl : s < p)
    (row : p+s=4*K) (hD : D ∣ K^2) (norm : s ∣ p^2+4*D) : Sol p := by
  have hc : p.Coprime 4 := by
    apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_right 4 K)
    rw [←row,Nat.coprime_self_add_right]
    exact Nat.coprime_of_lt_prime hs.ne' hl hp
  exact Numerator.Three.scale (q:=1) (by decide)
    (by rw [mul_one]; exact (Numerator.criterion hp hc).mpr ⟨K,s,D,row,hD,norm⟩)

/-- The extra copy of q can pay for any missing factors. -/
theorem reroute (hp : p.Prime) (hm : p%4=1) (hs : 0 < s) (hl : s < p)
    (row : p+s=4*q*W) (norm : s ∣ p^2+4*q*v) (hd : v ∣ q*W^2) :
    Route p s (q*v) ∧ Sol p := by
  rw [mul_assoc] at row norm
  have h : q*v ∣ (q*W)^2 := by
    rw [mul_pow,sq q,mul_assoc];exact Nat.mul_dvd_mul_left _ hd
  exact ⟨(criterion hp hm hs hl row).mpr ⟨h,norm⟩,solution hp hs hl row h norm⟩

/-- For 2 and 3 even the coprimality with the trial multiplier drops out. -/
theorem single (hp : p.Prime) (hm : p%24=1) (hs : 0 < s) (hl : s < p)
    (row : p+s=4*q*W) (hn : J(q | p) = -1) (h : l=2 ∨ l=3)
    (norm : s ∣ p^2+4*q*l) : Route p s (q*l) ∧ Sol p := by
  have h4 : p%4=1 := by omega
  apply reroute hp h4 hs hl row norm
  by_cases hq : l ∣ q
  · exact dvd_mul_of_dvd_left hq _
  have hj := SmallComplement.symbol hp h4 hs hl row hn norm
  exact dvd_mul_of_dvd_right ((SmallComplement.small hm row h hq hj).trans
    (dvd_pow_self _ (by decide))) _

/-- The original v=2 fails on W=27. The same norm produces a route,
for instance with prime 19 and W=54. -/
theorem example2521 : ¬ 2 ∣ (27:ℕ)^2 ∧ Route 2521 1583 76 ∧ Sol 2521 := by
  refine ⟨by decide,?_⟩
  exact reroute (q:=38) (v:=2) (W:=27) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end ESC.NormReroute
