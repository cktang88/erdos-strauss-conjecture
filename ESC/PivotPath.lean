module

public import ESC.TensorHeight

@[expose] public section

/-! A divisible target cannot be an interior vertex of a path of misses.
No height, quotient or even target is needed at the middle vertex. -/
namespace ESC.PivotPath

open TensorHeight RemainderPair

variable {p x y a b i j u v k l n : ℕ} {q N : ℤ}

theorem primitive (p x y a : ℕ) :
    C p x y * p = (x * (↑(p/a) : ℤ) + ↑(p%x)) * C p a y +
      (↑y * (↑(p/a) : ℤ) + ↑y - ↑(p%y)) * side p x a := by
  have h : (↑(p%a) : ℤ) + ↑a * ↑(p/a) = ↑p := by exact_mod_cast Nat.mod_add_div p a
  unfold C side
  linear_combination ((x:ℤ) * ((y:ℤ) - ↑(p%y)) - ↑(p%x) * (y:ℤ)) * (-h)

private theorem switch (hq : Prime q) (hp : ¬ q ∣ (p:ℤ))
    (hu : ¬ q ∣ C p x y) (h : q ∣ C p a y) : ¬ q ∣ side p x a := by
  intro ha
  apply (hq.dvd_or_dvd (show q ∣ C p x y * p by
    rw [primitive]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right ha _))).elim hu hp

structure EndPoint (p x y i j k : ℕ) (N : ℤ) : Prop where
  pos : 0 < k
  quotient : 4*k ∣ p/i+p/j+1
  pivot : C p i y * C p x j ≡ C p x y * k [ZMOD N]
  height : |C p i j - k| < N

private theorem extract (hu : IsCoprime N (C p x y)) (h : EndPoint p x y i j k N)
    (hd : N ∣ side p x i * side p y j) : Match p := by
  have he : N ∣ minor p x y i j := by rw [factor]; exact dvd_neg.mpr hd
  have hm : minor p x y i j ≡ C p x y * (C p i j - k) [ZMOD N] := by
    unfold minor
    rw [mul_sub]
    exact (Int.ModEq.refl _).sub h.pivot
  have heq := Int.eq_zero_of_abs_lt_dvd (hu.dvd_of_dvd_mul_left (hm.dvd_iff.mp he)) h.height
  have hg : gap p i j = k := by
    unfold gap
    unfold C at heq
    rw [mul_sub,mul_comm (i:ℤ) (↑(p%j):ℤ)] at heq
    omega
  exact ⟨i,j,by rw [hg]; exact h.pos,by rw [hg]; exact h.quotient⟩

/-- Before testing either endpoint, one side must take the full prime power. -/
theorem concentrate (hq : Prime q) (hp : ¬ q ∣ (p:ℤ)) (hn : 0 < n)
    (hu : IsCoprime (q^n) (C p x y))
    (hc : q^n ∣ minor p x y i b) (hd : q^n ∣ minor p x y a v)
    (hz : q ∣ C p a y * C p x b) : q^n ∣ side p x i ∨ q^n ∣ side p y v := by
  have hP : ¬ q ∣ C p x y := hq.coprime_iff_not_dvd.mp (hu.of_isCoprime_of_dvd_left
    (dvd_pow_self q (Nat.ne_of_gt hn)))
  rw [factor,dvd_neg] at hc hd
  rcases hq.dvd_or_dvd hz with h|h
  · exact .inr (hq.pow_dvd_of_dvd_mul_left n (switch hq hp hP h) hd)
  · have symm (a b : ℕ) : C p a b = C p b a := by unfold C; ring
    rw [symm] at h hP
    rw [mul_comm] at hc
    exact .inl (hq.pow_dvd_of_dvd_mul_left n (switch hq hp hP h) hc)

/-- At a middle vertex with a zero pivot product modulo q, the
two cross divisibilities force one of the two endpoints. -/
theorem bridge (hq : Prime q) (hp : ¬ q ∣ (p:ℤ)) (hn : 0 < n)
    (hu : IsCoprime (q^n) (C p x y))
    (left : EndPoint p x y i j k (q^n)) (right : EndPoint p x y u v l (q^n))
    (hc : q^n ∣ minor p x y i b) (hd : q^n ∣ minor p x y a v)
    (hz : q ∣ C p a y * C p x b) : Match p := by
  rcases concentrate hq hp hn hu hc hd hz with h|h
  · exact extract hu left (dvd_mul_of_dvd_left h _)
  · exact extract hu right (dvd_mul_of_dvd_right h _)

/-- One cross is enough if the crossed signed gap is zero mod q.
No condition is imposed on the other cross. -/
theorem single (hq : Prime q) (hp : ¬ q ∣ (p:ℤ)) (hn : 0 < n)
    (hu : IsCoprime (q^n) (C p x y))
    (left : EndPoint p x y i j k (q^n)) (right : EndPoint p x y u v l (q^n))
    (hc : q^n ∣ minor p x y i v) (hz : q ∣ C p i v) : Match p := by
  apply bridge hq hp hn hu left right hc hc
  have hd := (dvd_pow_self q (Nat.ne_of_gt hn)).trans hc
  unfold minor at hd
  simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_right hz (C p x y)) hd

/-- For any prime power the crossing condition can use a common
quotient bucket and opposite residues of the two crossed indices. -/
theorem buckets (hq : Prime q) (hp : ¬ q ∣ (p:ℤ)) (hn : 0 < n)
    (hu : IsCoprime (q^n) (C p x y))
    (left : EndPoint p x y i j k (q^n)) (right : EndPoint p x y u v l (q^n))
    (hc : q^n ∣ minor p x y i v)
    (hs : q ∣ (↑(i+v) : ℤ)) (hf : q ∣ (↑(p/i+p/v+1) : ℤ)) : Match p := by
  apply single hq hp hn hu left right hc
  have he : C p i v = ↑(p/i+p/v+1) * (↑i*↑v) - (p:ℤ) * ↑(i+v) := by
    have h : (↑(p/i) + ↑(p/v))*(i:ℤ)*v +
        (↑(p%i)*↑v + ↑(p%v)*↑i) = (p:ℤ)*(↑i+↑v) := by
      exact_mod_cast expand p i v
    unfold C
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination -h
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hs _)

end ESC.PivotPath
