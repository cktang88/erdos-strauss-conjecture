module

public import ESC.RemainderPair

@[expose] public section

/-! Product and prime-power bounds for three shared labels on either side. -/
namespace ESC.TensorHeight

open RemainderPair

/-- Signed gaps. The cross entries need not be positive. -/
def C (p a b : ℕ) : ℤ :=
  (a:ℤ) * ((b:ℤ) - ↑(p%b)) - ↑(p%a) * (b:ℤ)

def minor (p x y a b : ℕ) :=
  C p x y * C p a b - C p a y * C p x b

variable {p x y a b u v k l n : ℕ} {N t : ℤ}

theorem rank (p x y a b u v : ℕ) :
    minor p x y a b * minor p x y u v = minor p x y a v * minor p x y u b := by
  unfold minor C
  ring

/-- Two targets may differ. The congruences do not involve either target entry. -/
structure Block (p x y a b u v k l : ℕ) (N : ℤ) : Prop where
  pivot : IsCoprime N (C p x y)
  left : C p a y * C p x b ≡ C p x y * k [ZMOD N]
  right : C p u y * C p x v ≡ C p x y * l [ZMOD N]
  cross : N ∣ minor p x y a v
  other : N ∣ minor p x y u b

private theorem errors (H : Block p x y a b u v k l N) :
    minor p x y a b ≡ C p x y * (C p a b - k) [ZMOD N] ∧
    minor p x y u v ≡ C p x y * (C p u v - l) [ZMOD N] := by
  unfold minor
  rw [mul_sub,mul_sub (C p x y) (C p u v)]
  exact ⟨(Int.ModEq.refl _).sub H.left,(Int.ModEq.refl _).sub H.right⟩

theorem product (H : Block p x y a b u v k l N) :
    N ∣ (C p a b - k) * (C p u v - l) := by
  obtain ⟨h,g⟩ := errors H
  have he := (h.mul g).dvd_iff.mp (by rw [rank];exact dvd_mul_of_dvd_left H.cross _)
  rw [mul_mul_mul_comm] at he
  exact (H.pivot.mul_right H.pivot).dvd_of_dvd_mul_left he

private theorem split (ht : Prime t) {A B : ℤ} (hs : t^n*t^n ∣ A*B) :
    t^n ∣ A ∨ t^n ∣ B := by
  induction n generalizing A B with
  | zero => simp
  | succ n ih =>
    have hd : t^(n+1) ∣ A*B := dvd_trans (dvd_mul_right ..) hs
    by_cases ha : t ∣ A
    · by_cases hb : t ∣ B
      · obtain ⟨a,rfl⟩ := ha
        obtain ⟨b,rfl⟩ := hb
        rw [pow_succ',mul_mul_mul_comm,mul_mul_mul_comm t a] at hs
        exact (ih ((mul_dvd_mul_iff_left (mul_ne_zero ht.ne_zero ht.ne_zero)).mp hs)).imp
          (fun h => by rw [pow_succ'];exact mul_dvd_mul_left _ h)
          (fun h => by rw [pow_succ'];exact mul_dvd_mul_left _ h)
      · exact .inl ((ht.coprime_iff_not_dvd.mpr hb).pow_left.dvd_of_dvd_mul_right hd)
    · exact .inr ((ht.coprime_iff_not_dvd.mpr ha).pow_left.dvd_of_dvd_mul_left hd)

theorem local_or (ht : Prime t) (H : Block p x y a b u v k l (t^n)) :
    t^n ∣ C p a b - k ∨ t^n ∣ C p u v - l := by
  obtain ⟨h,g⟩ := errors H
  have hs := mul_dvd_mul H.cross H.other
  rw [← rank] at hs
  exact (split ht hs).imp (fun e => H.pivot.dvd_of_dvd_mul_left (h.dvd_iff.mp e))
    (fun e => H.pivot.dvd_of_dvd_mul_left (g.dvd_iff.mp e))

private theorem win (hk : 0 < k) (hf : 4*k ∣ p/a+p/b+1)
    (he : C p a b - k = 0) : Match p := by
  have hg : gap p a b = k := by
    unfold gap
    unfold C at he
    rw [mul_sub,mul_comm (a:ℤ) (↑(p%b):ℤ)] at he
    omega
  exact ⟨a,b,hg.symm ▸ hk,by rwa [hg]⟩

theorem force (H : Block p x y a b u v k l N)
    (hk : 0 < k) (hl : 0 < l) (hf : 4*k ∣ p/a+p/b+1) (hg : 4*l ∣ p/u+p/v+1)
    (h : |(C p a b - k) * (C p u v - l)| < N) : Match p := by
  exact (mul_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (product H) h)).elim
    (win hk hf) (win hl hg)

theorem force_power (ht : Prime t) (H : Block p x y a b u v k l (t^n))
    (hk : 0 < k) (hl : 0 < l) (hf : 4*k ∣ p/a+p/b+1) (hg : 4*l ∣ p/u+p/v+1)
    (h : |C p a b - k| < t^n) (g : |C p u v - l| < t^n) : Match p := by
  exact (local_or ht H).elim (fun e => win hk hf (Int.eq_zero_of_abs_lt_dvd e h))
    (fun e => win hl hg (Int.eq_zero_of_abs_lt_dvd e g))

def side (p x i : ℕ) : ℤ := (x:ℤ) * ↑(p%i) - (i:ℤ) * ↑(p%x)

theorem factor (p x y a b : ℕ) :
    minor p x y a b = -(side p x a * side p y b) := by
  unfold minor side C
  ring

private theorem step (ht : Prime t) {A B : ℤ} {i : ℕ} (h : t^n ∣ A*B)
    (g : ¬ t^n ∣ t^i * B) : t^(i+1) ∣ A := by
  induction i generalizing A n with
  | zero =>
    rw [pow_zero,one_mul] at g
    rw [pow_one]
    by_contra ha
    exact g (ht.pow_dvd_of_dvd_mul_left n ha h)
  | succ i ih =>
    cases n with
    | zero => simp at g
    | succ n =>
      have ha : t ∣ A := by
        by_contra he
        exact g (dvd_mul_of_dvd_right (ht.pow_dvd_of_dvd_mul_left _ he h) _)
      obtain ⟨c,rfl⟩ := ha
      rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left ht.ne_zero] at h
      rw [pow_succ',pow_succ' t i,mul_assoc,mul_dvd_mul_iff_left ht.ne_zero] at g
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih h g)

/-- Only a directed path of n crosses, on n+1 candidates, is needed.
The edge i goes from row i+1 to column i. -/
theorem chain (A B K : ℕ → ℕ) (ht : Prime t) (hu : IsCoprime (t^n) (C p x y))
    (hc : ∀ i < n, t^n ∣ minor p x y (A (i+1)) (B i))
    (hq : ∀ i ≤ n, C p (A i) y * C p x (B i) ≡ C p x y * K i [ZMOD t^n])
    (hf : ∀ i ≤ n, 0 < K i ∧ 4*K i ∣ p/A i+p/B i+1)
    (hh : ∀ i ≤ n, |C p (A i) (B i) - K i| < t^n) : Match p := by
  by_contra fail
  have miss (i : ℕ) (hi : i ≤ n) : ¬ t^n ∣ side p x (A i) * side p y (B i) := by
    intro he
    have hd : t^n ∣ minor p x y (A i) (B i) := by rw [factor];exact dvd_neg.mpr he
    have hv : minor p x y (A i) (B i) ≡ C p x y * (C p (A i) (B i) - K i) [ZMOD t^n] := by
      unfold minor
      rw [mul_sub]
      exact (Int.ModEq.refl _).sub (hq i hi)
    exact fail (win (hf i hi).1 (hf i hi).2 (Int.eq_zero_of_abs_lt_dvd
      (hu.dvd_of_dvd_mul_left (hv.dvd_iff.mp hd)) (hh i hi)))
  have grow (i : ℕ) (hi : i ≤ n) : t^i ∣ side p x (A i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hx := hc i hi
      rw [factor,dvd_neg] at hx
      exact step ht hx (fun h => miss i (by omega)
        (h.trans (mul_dvd_mul (ih (by omega)) (dvd_refl _))))
  exact miss n le_rfl (dvd_mul_of_dvd_left (grow n le_rfl) _)

end ESC.TensorHeight
