module

public import ESC.Fiber
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ESC.RemainderPair
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! A single Jacobi sign on each shared label simultaneously orients
projected products from both rows if there is no solution. -/
namespace ESC.SharedLabel

open scoped NumberTheorySymbols

variable {p t K x y : ℕ} {e : ℤ}

def Row (p t K : ℕ) : Prop :=
  0 < t ∧ (p*t+1 = 4*K ∨ (p+t = 4*K ∧ t < p))

theorem Row.transfer (h : Row p t K) (ho : p%4=1) (hx : x ∣ K) :
    J(x | t) = J(x | p) := by
  obtain ⟨ht, he | ⟨he,_⟩⟩ := h
  · have hK : 0 < K := by omega
    have hJ := jacobi_of_neg_one (Nat.pos_of_dvd_of_pos hx hK)
      (show 4*x ∣ p*t+1 by rw [he]; exact Nat.mul_dvd_mul_left 4 hx)
    rw [jacobiSym.mul_right' _ (by omega : p ≠ 0) ht.ne'] at hJ
    rcases jacobiSym.trichotomy x p with h|h|h <;> rw [h] at hJ ⊢ <;> omega
  · exact sign_flip_modulus (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
      (Nat.pos_of_dvd_of_pos hx (by omega))
      (by rw [add_comm,he]; exact Nat.mul_dvd_mul_left 4 hx)

theorem Row.nonzero (h : Row p t K) (hp : p.Prime) (hx : x ∣ K) :
    J(x | p) ≠ 0 := by
  have co : p.Coprime K := by
    apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_left K 4)
    rcases h with ⟨ht,he|⟨he,hlt⟩⟩
    · rw [← he]; simp
    rw [← he,Nat.coprime_comm,Nat.coprime_self_add_left]
    exact (Nat.coprime_of_lt_prime ht.ne' hlt hp).symm
  let : NeZero p := ⟨hp.ne_zero⟩
  intro h0
  have := jacobiSym.eq_zero_iff_not_coprime.mp h0
  rw [Int.gcd_natCast_natCast] at this
  exact this (co.of_dvd_right hx).symm

theorem Row.hit (h : Row p t K) (hp : p.Prime) (hx : x ∣ K) (hy : y ∣ K)
    (hs : t ∣ x+y) : Sol p := by
  obtain ⟨ht, he | ⟨he,_⟩⟩ := h
  · let : NeZero t := ⟨ht.ne'⟩
    have eq : p*t+1 = 4*1*K := by simpa using he
    exact Mixing.solve hp eq ((Fiber.score_iff eq).mpr
      ⟨x,y,hx,hy,by simpa using hs⟩)
  exact (atOffset_of_pair hp.pos he (hx.trans (Nat.dvd_mul_left ..))
    (hy.trans (Nat.dvd_mul_left ..)) hs).sol

def Link (p x y : ℕ) (e : ℤ) : Prop :=
  ∃ t K u v : ℕ, Row p t K ∧ x*u ∣ K ∧ y*v ∣ K ∧
    J(u | p) = e * J(v | p) ∧ (x*u ≡ y*v [MOD t] ∨ t ∣ x*u+y*v)

theorem Link.left (h : Link p x y e) (hp : p.Prime) : J(x | p) ≠ 0 := by
  obtain ⟨_,_,_,_,hr,hx,_⟩ := h
  exact hr.nonzero hp ((Nat.dvd_mul_right ..).trans hx)

theorem Link.transport (h : Link p x y e) (hp : p.Prime) (ho : p%4=1)
    (hn : ¬ Sol p) : J(y | p) = e * J(x | p) := by
  obtain ⟨t,K,u,v,hr,hx,hy,hj,hh|hh⟩ := h
  · have he : J((x*u : ℕ) | p) = J((y*v : ℕ) | p) := by
      rw [← hr.transfer ho hx,← hr.transfer ho hy]
      exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hh)
    rw [Nat.cast_mul,Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,hj] at he
    apply mul_right_cancel₀ (hr.nonzero hp ((Nat.dvd_mul_left v y).trans hy))
    rw [← he]; ring
  exact (hn (hr.hit hp hx hy hh)).elim

/-- A joint product over the same labels cancels one copy of every sign.
The modulus and even the row type may vary from edge to edge. -/
theorem force {ι : Type} [Fintype ι] (hp : p.Prime) (ho : p%4=1)
    (f : ι → ℕ) (σ : Equiv.Perm ι) (w : ι → ℤ)
    (h : ∀ i, Link p (f i) (f (σ i)) (w i))
    (hw : ∏ i, w i ≠ 1) : Sol p := by
  by_contra hn
  have hnz : (∏ i, J(f i | p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (h i).left hp
  have hprod : (∏ i, J(f (σ i) | p)) = ∏ i, w i * J(f i | p) :=
    Finset.prod_congr rfl fun i _ => (h i).transport hp ho hn
  rw [Finset.prod_mul_distrib,Equiv.prod_comp σ (fun i => J(f i | p))] at hprod
  exact hw (mul_right_cancel₀ hnz (by rw [one_mul];exact hprod.symm))

theorem odd {ι : Type} [Fintype ι] (hp : p.Prime) (ho : p%4=1)
    (f : ι → ℕ) (σ : Equiv.Perm ι)
    (h : ∀ i, Link p (f i) (f (σ i)) (-1))
    (hn : Odd (Fintype.card ι)) : Sol p := by
  apply force hp ho f σ (fun _ => -1) h
  rw [Finset.prod_const,Finset.card_univ,hn.neg_one_pow]
  decide

theorem triangle {z : ℕ} (hp : p.Prime) (ho : p%4=1)
    (h : Link p x y (-1)) (k : Link p y z (-1)) (l : Link p z x (-1)) : Sol p := by
  by_contra hn
  have := h.left hp
  have a := h.transport hp ho hn
  have b := k.transport hp ho hn
  have c := l.transport hp ho hn
  omega

/-- Integer combinations of projected links with a common pair of endpoints.
The first output is the unweighted entry and the second has the local signs. -/
inductive Entry (p x y : ℕ) : ℤ → ℤ → Prop
  | zero : Entry p x y 0 0
  | same (h : x=y) (z : ℤ) : Entry p x y z z
  | term {e : ℤ} (h : Link p x y e) (z : ℤ) : Entry p x y z (z*e)
  | add {a b c d : ℤ} (h : Entry p x y a b) (k : Entry p x y c d) :
      Entry p x y (a+c) (b+d)

theorem Entry.balance {a b : ℤ} (h : Entry p x y a b) (hp : p.Prime)
    (ho : p%4=1) (hn : ¬ Sol p) :
    J(y | p) * a = b * J(x | p) := by
  induction h with
  | zero => simp
  | same he z => rw [he,mul_comm]
  | term he z => rw [he.transport hp ho hn]; ring
  | add _ _ ih ik => rw [mul_add,add_mul,ih,ik]

/-- The diagonal sign change must work simultaneously for all entries.
Any change of determinant forces a solution. -/
theorem det_force {ι : Type} [Fintype ι] [DecidableEq ι]
    (hp : p.Prime) (ho : p%4=1) (f : ι → ℕ)
    (hf : ∀ i, J(f i | p) ≠ 0) (A B : Matrix ι ι ℤ)
    (h : ∀ i j, Entry p (f j) (f i) (A i j) (B i j))
    (hd : A.det ≠ B.det) : Sol p := by
  by_contra hn
  let s : ι → ℤ := fun i => J(f i | p)
  have he : Matrix.diagonal s * A = B * Matrix.diagonal s := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (h i j).balance hp ho hn
  have hz : (Matrix.diagonal s).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  have hd' := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm B.det] at hd'
  exact hd (mul_left_cancel₀ hz hd')

/-- Three different reciprocal moduli share the same three labels. -/
theorem control : Sol 2636929 := by
  apply triangle (x:=1) (y:=2) (z:=19) (by norm_num) (by decide)
  · refine ⟨103,67900922,719,1,⟨by decide,.inl (by decide)⟩,by decide,by decide,?_,?_⟩
    · norm_num
    · right; decide
  · refine ⟨175,115365644,1517969,2,⟨by decide,.inl (by decide)⟩,by decide,by decide,?_,?_⟩
    · norm_num
    · left; decide
  · refine ⟨251,165467295,138235,1,⟨by decide,.inl (by decide)⟩,by decide,by decide,?_,?_⟩
    · norm_num
    · left; decide

/-- The local bit on each incident leg, over the field of two elements. -/
def bit (a : ℤ) : ZMod 2 := if a = -1 then 1 else 0

theorem parity {z : ℕ} (hp : p.Prime) (ho : p%4=1) (hn : ¬Sol p)
    (h : Link p (x*y*z) 1 e) :
    bit e = bit (J(x | p)) + bit (J(y | p)) + bit (J(z | p)) := by
  have ht := h.transport hp ho hn
  rw [Nat.cast_one,jacobiSym.one_left,Nat.cast_mul,Nat.cast_mul,
    jacobiSym.mul_left,jacobiSym.mul_left] at ht
  rcases jacobiSym.trichotomy x p with a|a|a <;>
    rcases jacobiSym.trichotomy y p with b|b|b <;>
    rcases jacobiSym.trichotomy z p with c|c|c <;>
    rw [a,b,c] at ht ⊢ <;> norm_num at ht
  all_goals first | rw [show e = 1 by omega];decide | rw [show e = -1 by omega];decide

/-- Multiple edges at one cell retain the same three leg bits. -/
theorem modular {z : ℕ} {ι : Type} [Fintype ι] (hp : p.Prime) (ho : p%4=1) (hn : ¬Sol p)
    (w : ι → ℤ) (h : ∀ i, Link p (x*y*z) 1 (w i)) :
    (∑ i, bit (w i)) = (Fintype.card ι : ZMod 2) *
      (bit (J(x | p)) + bit (J(y | p)) + bit (J(z | p))) := by
  rw [Finset.sum_congr rfl (fun i _ => parity hp ho hn (h i)),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- A face with nonzero mixed difference violates the modular identity. -/
theorem face {a b z : ℕ} {i j k l : ℤ}
    (hp : p.Prime) (ho : p%4=1)
    (h₁ : Link p (x*y*z) 1 i) (h₂ : Link p (x*b*z) 1 j)
    (h₃ : Link p (a*y*z) 1 k) (h₄ : Link p (a*b*z) 1 l)
    (hm : bit i + bit l ≠ bit j + bit k) : Sol p := by
  by_contra hn
  apply hm
  rw [parity hp ho hn h₁,parity hp ho hn h₂,parity hp ho hn h₃,parity hp ho hn h₄]
  ring

end ESC.SharedLabel
