module

public import ESC.Remaining
public import ESC.Completion

@[expose] public section

/-! A square specialization controls divisors modulo a fixed part of a moving
offset. No simultaneous primality assertion is used here. -/

namespace ESC.FiniteEscape

open scoped NumberTheorySymbols

variable {n m p q x t h a b d u s : ℕ}

/-- Every divisor has positive Jacobi symbol, with multiplicities allowed. -/
def Positive (t n : ℕ) : Prop := ∀ d : ℕ, d ∣ n → J(d | t) = 1

theorem Positive.mul (hn : Positive t n) (hm : Positive t m) : Positive t (n*m) := by
  intro d hd
  obtain ⟨r,s,hr,hs,rfl⟩ := Nat.dvd_mul.mp hd
  rw [Nat.cast_mul,jacobiSym.mul_left,hn _ hr,hm _ hs,one_mul]

theorem Positive.pow (hn : Positive t n) (k : ℕ) : Positive t (n^k) := by
  induction k with
  | zero =>
    intro d hd
    rw [pow_zero] at hd
    rw [Nat.dvd_one.mp hd,Nat.cast_one,jacobiSym.one_left]
  | succ k ih => rw [pow_succ]; exact ih.mul hn

theorem prime_square (hp : p.Prime) (hc : a.Coprime t) (he : p ≡ a^2 [MOD t]) :
    Positive t p := by
  intro d hd
  rcases (Nat.dvd_prime hp).mp hd with rfl|rfl
  · rw [Nat.cast_one,jacobiSym.one_left]
  rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he),Nat.cast_pow]
  exact jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast];exact hc)

/-- Both a square specialization of 4x-p and of pt+1 give this seed.
The multiplier a² removes even prime powers from the offset. -/
theorem seed (ht : t%4=3) (ha : Odd a) (hb : Odd b) (hh : 0 < h)
    (hc : b.Coprime h) (he : 4*h ∣ t*a^2+b^2) : Positive t h := by
  intro d hd
  have ho : Odd t := Nat.odd_iff.mpr (by omega)
  have hf := sign_flip_modulus (p:=b^2) hb.pow (ho.mul ha.pow)
    (Nat.pos_of_dvd_of_pos hd hh) ((Nat.mul_dvd_mul_left 4 hd).trans he)
  have hj : J(d | b)^2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact (hc.of_dvd_right hd).symm
  have ha' : 0 < a := by have := Nat.odd_iff.mp ha; omega
  rw [jacobiSym.mul_right' _ (by omega) (by positivity),
    jacobiSym.pow_right,jacobiSym.pow_right,hj] at hf
  rcases jacobiSym.trichotomy d a with e|e|e <;> rw [e] at hf <;>
    norm_num at hf <;> exact hf

theorem Positive.no_opposite (hn : Positive t n) (ht : t%4=3)
    (ha : a ∣ n) (hb : b ∣ n) : ¬ t ∣ a+b := by
  intro h
  have he : J(-(a:ℤ) | t) = J(b | t) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add,add_comm]
    exact_mod_cast h
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega : t%2=1)),
    ZMod.χ₄_nat_three_mod_four ht,hn _ ha,hn _ hb] at he
  contradiction

/-- A fixed modulus dividing a moving offset suffices. This includes
denominators themselves divisible by p, with no coprimality at the full offset. -/
theorem Positive.no_completion (hn : Positive t (p*x)) (ht : t%4=3)
    (hp : 0 < p) (hx : 0 < x) (he : t ∣ 4*x-p) : ¬ Completes p x := by
  intro hit
  obtain ⟨_,d,e,hde,hd,_⟩ := (completes_iff_pair hp hx).mp hit
  exact (hn.mul hn).no_opposite ht (show d ∣ p*x*(p*x) from ⟨e,hde.symm⟩)
    (Nat.dvd_mul_right ..) (he.trans hd)

/-- Combine the specialization with arbitrarily many new prime factors.
The list can contain repeats and need not be coprime to the old factor. -/
theorem exclude (ht : t%4=3) (ha : Odd a) (hb : Odd b) (hh : 0 < h)
    (hc : b.Coprime h) (he : 4*h ∣ t*a^2+b^2)
    (hp : p.Prime) (hc' : q.Coprime t) (hpq : p ≡ q^2 [MOD t])
    (k : ℕ) (L : List ℕ) (hl : ∀ r ∈ L, r.Prime ∧ r ≡ 1 [MOD t])
    (hx : x = p^k*h*L.prod) (hx' : 0 < x) (hd : t ∣ 4*x-p) :
    ¬ Completes p x := by
  have hs := prime_square hp hc' hpq
  have h₀ := seed ht ha hb hh hc he
  have hL : Positive t L.prod := by
    clear hx
    induction L with
    | nil => simpa using hs.pow 0
    | cons r rs ih =>
      obtain ⟨hr,he⟩ := hl r (List.mem_cons_self ..)
      have h₁ := prime_square (a:=1) hr (Nat.coprime_one_left _) (by simpa using he)
      exact h₁.mul (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))
  have hw : Positive t (p*x) := by
    rw [hx]
    exact hs.mul (((hs.pow k).mul h₀).mul hL)
  exact hw.no_completion ht hp.pos hx' hd

/-- A coefficient of positive symbol rules out every norm divisor for
every u coprime to the input. No primality hypothesis on d or s. -/
theorem no_norm (hp : p%4=1) (hd : 0 < d) (hc : p.Coprime (4*d*u))
    (hj : J(d | p) = 1) (hs : s ∣ p^2+4*d*u^2) : ¬ 4*d*u ∣ s+p := by
  intro hh
  have h4d := (Nat.dvd_mul_right (4*d) u).trans hh
  have hs4 : s%4 = 3 := by have := (Nat.dvd_mul_right 4 d).trans h4d;omega
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have hds := sign_flip_modulus (Nat.odd_iff.mpr (by omega : p%2=1)) ho hd h4d
  have hps : (p:ℤ).gcd s = 1 := by
    rw [Int.gcd_natCast_natCast]
    apply Nat.Coprime.of_dvd_right hs
    rw [pow_two,Nat.coprime_mul_left_add_right,pow_two,← mul_assoc]
    exact hc.mul_right (hc.of_dvd_right (Nat.dvd_mul_left ..))
  have he : J(4*(d:ℤ)*u^2 | s) = J(-((p:ℤ)^2) | s) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add,add_comm]
    exact_mod_cast hs
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four ho,hds,hj,
    jacobiSym.pow_left,jacobiSym.neg _ ho,jacobiSym.sq_one' hps,
    ZMod.χ₄_nat_three_mod_four hs4] at he
  linarith only [he,sq_nonneg (J(u | s))]

end ESC.FiniteEscape
