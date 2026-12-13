module

public import ESC.Fiber

@[expose] public section

/-! Lift a marked divisor pair by one base-three digit at a time.
No analytic hypothesis is used. -/

namespace ESC.ThreeLift

variable {s t m n p q u v x y : ℕ}

/-- x and y agree modulo s but differ at the next digit. The two
choices of divisor can be made independently on the two sides. -/
theorem digit (hs : 3 ∣ s) (hu : ¬ 3 ∣ u) (h : s ∣ u+q*v)
    (hxy : s ∣ x-y) (hne : ¬ 3*s ∣ x-y) :
    3*s ∣ u*y+q*(v*y) ∨ 3*s ∣ u*x+q*(v*y) ∨ 3*s ∣ u*y+q*(v*x) := by
  have hyx : y ≤ x := by
    by_contra! hlt
    exact hne (by rw [Nat.sub_eq_zero_of_le hlt.le];simp)
  obtain ⟨d,hd⟩ := hxy
  have he : x = y+s*d := by omega
  have hnd : ¬ 3 ∣ d := fun h3 => hne (by rw [hd,mul_comm 3];exact Nat.mul_dvd_mul_left _ h3)
  have hnu : ¬ 3 ∣ u*d := by
    intro h3
    exact (Nat.prime_three.dvd_mul.mp h3).elim hu hnd
  have hz : 3 ∣ u*d+q*v*d := by
    rw [←add_mul]
    exact dvd_mul_of_dvd_left (hs.trans h) _
  obtain ⟨k,hk⟩ := h
  have aux (a b c : ℕ) (hb : ¬ 3 ∣ b) (hbc : 3 ∣ b+c) :
      3 ∣ a ∨ 3 ∣ a+b ∨ 3 ∣ a+c := by
    have hb' : b%3 = 1 ∨ b%3 = 2 := by omega
    have ha' : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
    rcases hb' with h|h <;> rcases ha' with h'|h'|h' <;> omega
  have hh := aux (k*y) _ _ hnu hz
  have H (z : ℕ) (hz : 3 ∣ z) : 3*s ∣ s*z := by
    rw [mul_comm 3];exact Nat.mul_dvd_mul_left _ hz
  rcases hh with h0|h1|h2
  · left
    rw [show u*y+q*(v*y) = s*(k*y) by rw [←mul_assoc s,←hk];ring]
    exact H _ h0
  · right;left
    rw [he,show u*(y+s*d)+q*(v*y) = s*(k*y+u*d) by
      rw [mul_add s,←mul_assoc s,←hk];ring]
    exact H _ h1
  · right;right
    rw [he,show u*y+q*(v*(y+s*d)) = s*(k*y+q*v*d) by
      rw [mul_add s,←mul_assoc s,←hk];ring]
    exact H _ h2

def Pair (s q m : ℕ) : Prop := ∃ u v : ℕ, u ∣ m ∧ v ∣ m ∧ s ∣ u+q*v

/-- The extra factors used at different stages have product n.
Within one stage x and y only need to divide its factor separately. -/
inductive Chain (s : ℕ) : ℕ → ℕ → Prop where
  | start : Chain s 1 s
  | step {n t z x y : ℕ} (prev : Chain s n t) (hx : x ∣ z) (hy : y ∣ z)
      (h : t ∣ x-y) (hne : ¬ 3*t ∣ x-y) : Chain s (n*z) (3*t)

theorem Chain.multiple (h : Chain s n t) : s ∣ t := by
  induction h with
  | start => exact dvd_refl _
  | step _ _ _ _ _ ih => exact dvd_mul_of_dvd_right ih _

theorem Chain.lift (hc : Chain s n t) (hs : 3 ∣ s) (hm : ¬ 3 ∣ m*n)
    (hp : Pair s q m) : Pair t q (m*n) := by
  induction hc with
  | start => simpa using hp
  | @step n t z x y prev hx hy h hne ih =>
    rw [← mul_assoc] at hm ⊢
    have hm' : ¬ 3 ∣ m*n := fun hh => hm (dvd_mul_of_dvd_left hh _)
    obtain ⟨u,v,hu,hv,ht⟩ := ih hm'
    have h3 : ¬ 3 ∣ u := fun hh => hm' (hh.trans hu)
    rcases digit (hs.trans prev.multiple) h3 ht h hne with h0|h1|h2
    · exact ⟨u*y,v*y,Nat.mul_dvd_mul hu hy,Nat.mul_dvd_mul hv hy,h0⟩
    · exact ⟨u*x,v*y,Nat.mul_dvd_mul hu hx,Nat.mul_dvd_mul hv hy,h1⟩
    · exact ⟨u*y,v*x,Nat.mul_dvd_mul hu hy,Nat.mul_dvd_mul hv hx,h2⟩

theorem Chain.solve [NeZero t] (hc : Chain s n t) (hs : 3 ∣ s)
    (h : Pair s q m) (hp : p.Prime) (eq : p*t+1 = 4*q*(m*n)) : Sol p := by
  have hm : ¬ 3 ∣ m*n := by
    intro hh
    have h1 : 3 ∣ p*t+1 := by rw [eq];exact dvd_mul_of_dvd_right hh _
    have h0 : 3 ∣ p*t := dvd_mul_of_dvd_right (hs.trans hc.multiple) _
    omega
  exact Mixing.solve hp eq ((Fiber.score_iff eq).mpr (hc.lift hs hm h))

/-- Failure forbids even a single collision in the complementary factor
that splits at the next digit. -/
theorem rigid [NeZero (3*s)] (hs : 3 ∣ s) (hp : p.Prime)
    (eq : p*(3*s)+1 = 4*q*(m*n)) (miss : ¬ Sol p) (h : Pair s q m)
    (hx : x ∣ n) (hy : y ∣ n) (hxy : s ∣ x-y) : 3*s ∣ x-y := by
  by_contra hne
  have hc : Chain s n (3*s) := by
    simpa using Chain.step (Chain.start (s:=s)) hx hy hxy hne
  exact miss (hc.solve hs h hp eq)

theorem example_840841 : Sol 840841 := by
  have h1 : Chain 3 (1*7) 9 :=
    .step .start (x:=7) (y:=1) (by decide) (by decide) (by decide) (by decide)
  have h2 : Chain 3 (1*7*73) 27 :=
    .step h1 (x:=73) (y:=1) (by decide) (by decide) (by decide) (by decide)
  exact h2.solve (q:=1) (m:=11107) (by decide)
    ⟨1,29,by decide,by decide,by decide⟩ (by norm_num) (by decide)

end ESC.ThreeLift
