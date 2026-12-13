module

public import ESC.NormParity

@[expose] public section

/-! Parity at arbitrary multipliers. -/
namespace ESC.AllParity

open scoped NumberTheorySymbols
open Leaves
open scoped Classical

variable {p l n v d u : ℕ}

/-- A finite set paired by the norm equation. Remove orientations
with nonunit b*x - 2*a to work over rings with zero divisors. -/
theorem localize (S : Finset (ZMod n)) (a b : ZMod n) (ha : IsUnit a)
    (h2 : IsUnit (2 : ZMod n))
    (hc : ∀ x ∈ S, ∃ y ∈ S, b*x*y = a*(x+y)) :
    Odd (S.filter (fun x => IsUnit (b*x-2*a))).card ↔ 0 ∈ S := by
  let f (x : ZMod n) := (b*x-a)⁻¹ * (a*x)
  have pair (x y : ZMod n) (he : b*x*y = a*(x+y)) : f x = y := by
    have hm : (b*x-a)*(b*y-a) = a*a := by linear_combination b*he
    have hx := (IsUnit.mul_iff.mp (show IsUnit ((b*x-a)*(b*y-a)) by rw [hm];exact ha.mul ha)).1
    apply hx.mul_right_inj.mp
    unfold f
    rw [← mul_assoc,ZMod.mul_inv_of_unit _ hx,one_mul]
    linear_combination -he
  have keep (x y : ZMod n) (he : b*x*y = a*(x+y))
      (hx : IsUnit (b*x-2*a)) : IsUnit (b*y-2*a) := by
    have hm : (b*x-a)*(b*y-2*a) = -a*(b*x-2*a) := by linear_combination b*he
    exact (IsUnit.mul_iff.mp (show IsUnit ((b*x-a)*(b*y-2*a)) by rw [hm]; exact ha.neg.mul hx)).2
  let W := S.filter (fun x => IsUnit (b*x-2*a))
  have both (x : ZMod n) (hx : x ∈ W) :
      f x ∈ W ∧ f (f x) = x ∧ (f x = x ↔ x = 0) := by
    obtain ⟨hx,hg⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,hy,he⟩ := hc x hx
    rw [pair x y he]
    refine ⟨Finset.mem_filter.mpr ⟨hy,keep x y he hg⟩,pair y x (by rw [mul_right_comm,he,add_comm x]),?_⟩
    constructor
    · rintro rfl
      apply hg.mul_right_inj.mp
      linear_combination he
    · intro h
      subst x
      apply ha.mul_right_inj.mp
      linear_combination -he
  rw [NormParity.odd_card W f 0 (fun x hx => (both x hx).1)
    (fun x hx => (both x hx).2.1) (fun x hx => (both x hx).2.2)]
  have hg : IsUnit (b*0-2*a) := by rw [mul_zero,zero_sub]; exact (h2.mul ha).neg
  exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,hg⟩⟩

def classes (p l n v : ℕ) : Finset (ZMod n) :=
  ((p^2+l*n*v).divisors.filter (fun s => l ∣ s+p)).image
    (fun s : ℕ => (((s+p)/l : ℕ) : ZMod n))

theorem mem {x : ZMod n} (hp : 0 < p) (hl : 0 < l) :
    x ∈ classes p l n v ↔ ∃ s a : ℕ, s ∣ p^2+l*n*v ∧ s+p=l*a ∧ (a : ZMod n)=x := by
  rw [classes,Finset.mem_image]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hd,h4⟩ := Finset.mem_filter.mp hs
    exact ⟨s,_,(Nat.mem_divisors.mp hd).1,(Nat.mul_div_cancel' h4).symm,rfl⟩
  · rintro ⟨s,a,hs,he,rfl⟩
    exact ⟨s,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hs,by positivity⟩,a,he⟩,
      by rw [he,Nat.mul_div_cancel_left _ hl]⟩

theorem paired (hp : 0 < p) (hl : 0 < l) (hc : p.Coprime l) :
    ∀ x ∈ classes p l n v, ∃ y ∈ classes p l n v, l*x*y = p*(x+y) := by
  intro x hx
  obtain ⟨s,a,⟨w,he⟩,hs,rfl⟩ := (mem hp hl).mp hx
  have hd : l ∣ w+p := by
    apply hc.symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (show l ∣ l*n*v from ⟨n*v,by ring⟩)).mp
    exact ⟨a*w,by linarith only [he,congrArg (· * w) hs]⟩
  obtain ⟨b,hw⟩ := hd
  refine ⟨b,(mem hp hl).mpr ⟨w,b,⟨s,he.trans (mul_comm _ _)⟩,hw,rfl⟩,?_⟩
  have eq : l*a*b = p*(a+b)+n*v := by
    apply Nat.eq_of_mul_eq_mul_left hl
    linarith only [he,congrArg₂ (· * ·) hs hw,congrArg (p * ·) hs,congrArg (p * ·) hw]
  have h := congrArg (fun k : ℕ => (k : ZMod n)) eq
  simpa using h

noncomputable def kept (p l n v : ℕ) : Finset (ZMod n) :=
  (classes p l n v).filter (fun x => IsUnit (l*x-2*p))

/-- The odd part n may have arbitrarily many prime factors, including repeats.
There is no sign or primality assumption in this equivalence. -/
theorem exact (hp : 0 < p) (hl : 0 < l) (hn : Odd n) (hc : p.Coprime (l*n)) :
    Odd (kept p l n v).card ↔ ∃ s : ℕ, s ∣ p^2+l*n*v ∧ l*n ∣ s+p := by
  have ha : IsUnit (p : ZMod n) :=
    (ZMod.isUnit_iff_coprime ..).mpr (hc.of_dvd_right (Nat.dvd_mul_left ..))
  have h2 : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
  rw [kept,localize _ (p : ZMod n) (l : ZMod n) ha h2
      (paired hp hl (hc.of_dvd_right (Nat.dvd_mul_right ..))),mem hp hl]
  constructor
  · rintro ⟨s,a,hs,he,ha⟩
    obtain ⟨k,rfl⟩ := (ZMod.natCast_eq_zero_iff a n).mp ha
    exact ⟨s,hs,k,by rw [he];ring⟩
  · rintro ⟨s,hs,k,he⟩
    exact ⟨s,n*k,hs,by rw [he];ring,by simp⟩

def Wins (p : ℕ) : Prop :=
  ∃ d u k n : ℕ, 11 ≤ d ∧ J(d | p) = -1 ∧ 0 < u ∧ 4*d*u < p ∧
    Odd n ∧ d*u=2^k*n ∧ Odd (kept p (4*2^k) n u).card

theorem iff_match (hp : p.Prime) : Wins p ↔ NormDivisor.Match p := by
  have hit (d u k n : ℕ) (hd : 11 ≤ d) (hu : 0 < u) (hb : 4*d*u < p)
      (hn : Odd n) (he : d*u=2^k*n) : Odd (kept p (4*2^k) n u).card ↔
        ∃ s : ℕ, s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p := by
    have hx : 4*2^k*n=4*d*u := by rw [mul_assoc,← he,mul_assoc]
    have hc := Nat.coprime_of_lt_prime (show 4*d*u ≠ 0 by positivity) hb hp
    rw [exact hp.pos (by positivity) hn (by rwa [hx]),hx,mul_assoc (4*d) u u,← sq]
  constructor
  · rintro ⟨d,u,k,n,hd,hj,hu,hb,hn,he,hh⟩
    obtain ⟨s,hs,ht⟩ := (hit d u k n hd hu hb hn he).mp hh
    exact ⟨d,u,s,hd,hj,hu,hb,hs,ht⟩
  · rintro ⟨d,u,s,hd,hj,hu,hb,hs,ht⟩
    obtain ⟨k,n,hn,he⟩ := Nat.exists_eq_two_pow_mul_odd (show d*u ≠ 0 by positivity)
    exact ⟨d,u,k,n,hd,hj,hu,hb,hn,he,(hit d u k n hd hu hb hn he).mpr ⟨s,hs,ht⟩⟩

theorem conjecture_iff : Conjecture ↔ ∀ p, Core p → ¬ First p → Wins p := by
  rw [NormDivisor.conjecture_iff]
  exact forall_congr' fun _ => forall_congr' fun hc =>
    forall_congr' fun _ => (iff_match hc.prime).symm

end ESC.AllParity
