module

public import ESC.ThreeLift
public import ESC.Mordell

@[expose] public section

/-! Start a ternary chain at any modulus. The first digit can be
a new CRT component. Later digits may share the old prime. -/

namespace ESC.RadixPair
open ThreeLift
variable {p q s t m n u v x y : ℕ}

theorem first (hs : ¬ 3 ∣ s) (hu : ¬ 3 ∣ u) (hv : ¬ 3 ∣ v)
    (hx : ¬ 3 ∣ x) (hy : ¬ 3 ∣ y)
    (h : s ∣ u+v) (hxy : s ∣ x-y) (hne : ¬ 3*s ∣ x-y) :
    3*s ∣ u+v ∨ 3*s ∣ u*x+v*y := by
  have co := Nat.prime_three.coprime_iff_not_dvd.mpr hs
  by_cases h3 : 3 ∣ u+v
  · exact .inl (co.mul_dvd_of_dvd_of_dvd h3 h)
  have hd : ¬ 3 ∣ x-y := fun h' => hne (co.mul_dvd_of_dvd_of_dvd h' hxy)
  have hyx : y ≤ x := by omega
  right
  apply co.mul_dvd_of_dvd_of_dvd
  · rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.mul_mod v]
    have he : (u%3=1 ∧ v%3=1) ∨ (u%3=2 ∧ v%3=2) := by omega
    have hf : (x%3=1 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=1) := by omega
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hf with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      rw [h₁,h₂,h₃,h₄]
  · rw [show u*x+v*y=(u+v)*y+u*(x-y) by
      linear_combination u*(Nat.sub_add_cancel hyx).symm]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hxy _)

theorem lift (hc : Chain s n t) (hm : ¬ 3 ∣ m*n) (hq : ¬ 3 ∣ q)
    (hb : Pair s q m) : Pair t q (m*n) := by
  induction hc with
  | start => simpa using hb
  | @step n t z x y _ hx hy hd hne ih =>
    rw [← mul_assoc] at hm ⊢
    have hm' : ¬ 3 ∣ m*n := fun hh => hm (dvd_mul_of_dvd_left hh _)
    have hz : ¬ 3 ∣ z := fun hh => hm (dvd_mul_of_dvd_right hh _)
    obtain ⟨u,v,hu,hv,ht⟩ := ih hm'
    have h3 : ¬ 3 ∣ u := fun hh => hm' (hh.trans hu)
    by_cases hs : 3 ∣ t
    · rcases digit hs h3 ht hd hne with h|h|h
      · exact ⟨u*y,v*y,Nat.mul_dvd_mul hu hy,Nat.mul_dvd_mul hv hy,h⟩
      · exact ⟨u*x,v*y,Nat.mul_dvd_mul hu hx,Nat.mul_dvd_mul hv hy,h⟩
      · exact ⟨u*y,v*x,Nat.mul_dvd_mul hu hy,Nat.mul_dvd_mul hv hx,h⟩
    have hqv : ¬ 3 ∣ q*v :=
      fun hh => hm' (((Nat.prime_three.dvd_mul.mp hh).resolve_left hq).trans hv)
    rcases first hs h3 hqv (fun hh => hz (hh.trans hx)) (fun hh => hz (hh.trans hy))
      ht hd hne with h|h
    · exact ⟨u,v,dvd_mul_of_dvd_left hu _,dvd_mul_of_dvd_left hv _,h⟩
    · exact ⟨u*x,v*y,Nat.mul_dvd_mul hu hx,Nat.mul_dvd_mul hv hy,by rwa [←mul_assoc]⟩

/-- Allows either target, -p or -q, in the projected divisor ratios. -/
theorem offset (hc : Chain s n t) (hp : 0 < p) (hp3 : ¬ 3 ∣ p)
    (ht : 3 ∣ t) (row : p+t=4*q*(m*n)) (hb : Pair s p m ∨ Pair s q m) :
    AtOffset p t := by
  have h : ¬ 3 ∣ 4*q*(m*n) := by rw [←row]; omega
  have hm : ¬ 3 ∣ m*n := fun hh => h (dvd_mul_of_dvd_right hh _)
  have hq : ¬ 3 ∣ q := fun hh => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)
  rw [mul_assoc] at row
  have dv : m*n ∣ q*(m*n) := Nat.dvd_mul_left ..
  have dv' := dv.trans (Nat.dvd_mul_left (q*(m*n)) p)
  rcases hb with hb|hb
  · obtain ⟨u,v,hu,hv,hd⟩ := lift hc hm hp3 hb
    exact atOffset_of_pair hp row (hu.trans dv') (Nat.mul_dvd_mul_left p (hv.trans dv)) hd
  obtain ⟨u,v,hu,hv,hd⟩ := lift hc hm hq hb
  exact atOffset_of_pair hp row (hu.trans dv')
    ((Nat.mul_dvd_mul_left q hv).trans (Nat.dvd_mul_left _ p)) hd

/-- The multiplier q may be left outside the pair in the transposed row. -/
theorem transpose (hc : Chain s n t) (hp : p.Prime) (ht : 3 ∣ t)
    (row : p*t+1=4*q*(m*n)) (hb : Pair s 1 m) : Sol p := by
  have h : ¬ 3 ∣ m*n := by
    intro hh
    have h1 : 3 ∣ p*t+1 := by rw [row]; exact dvd_mul_of_dvd_right hh _
    have h0 : 3 ∣ p*t := dvd_mul_of_dvd_right ht _
    omega
  obtain ⟨u,v,hu,hv,hd⟩ := lift hc h (by decide) hb
  have he : p*t+1=4*1*(q*(m*n)) := by rw [row,mul_one,mul_assoc]
  let : NeZero t := ⟨by intro h';rw [h',mul_zero,mul_assoc] at row;omega⟩
  exact Mixing.solve hp he ((Fiber.score_iff he).mpr
    ⟨u,v,hu.trans (Nat.dvd_mul_left ..),hv.trans (Nat.dvd_mul_left ..),hd⟩)

/-- A genuine first digit at 53. The base pair is (1,1). -/
theorem example108649 : AtOffset 108649 159 := by
  have hc : Chain 53 (1*938) 159 :=
    .step .start (x:=67) (y:=14) (by decide) (by decide) (by decide) (by decide)
  exact offset (m:=1) (q:=29) hc (by decide) (by decide) (by decide) (by decide)
    (.inl ⟨1,1,by decide,by decide,by decide⟩)

end ESC.RadixPair
