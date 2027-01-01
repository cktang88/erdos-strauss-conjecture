module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Selected elementary deductions used in the accompanying paper arguments.
Fourier inversion and the approximation error are hypotheses below.
No assumption on external manuscripts is built into this file.
-/

namespace ESC.NormSigns

/-- A signed head beating an upper bound on the absolute tail suffices.
The first hypothesis is the normalized Fourier count. -/
theorem signedHead {I : Type} (A B : Finset I) (d w : I → ℝ) (scale : ℝ)
    (hits : ℕ) (inv : scale * hits = 1 + (∑ h ∈ A, d h) + (∑ h ∈ B, d h))
    (tail : ∀ h ∈ B, |d h| ≤ w h)
    (win : (∑ h ∈ B, w h) < 1 + (∑ h ∈ A, d h)) : 0 < hits := by
  have lower : (∑ h ∈ B, -w h) ≤ ∑ h ∈ B, d h :=
    Finset.sum_le_sum (fun h hh => (abs_le.mp (tail h hh)).1)
  rw [Finset.sum_neg_distrib] at lower
  by_contra! h
  have hz : hits = 0 := by omega
  simp only [hz, Nat.cast_zero, mul_zero] at inv
  linarith

/-- A small correlation forces a translate with more than the specified
normalized multiplicity in every class. Here u is N times the mass.
Use a = 1/4 and b = 1/2 for the multiplicity variant. -/
theorem translate {G I : Type} [Fintype G] [Fintype I]
    (u f : G → I → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (approx : ∀ g j, |f g j - (u g j - 1)| ≤ 1-b-a)
    (win : (∑ g, ∏ j, (f g j)^2) < (a^2)^Fintype.card I) :
    ∀ g, ∃ j, b < u g j := by
  classical
  intro g
  by_contra! bad
  have bound (j : I) : a^2 ≤ (f g j)^2 := by
    have hf : f g j ≤ -a := by linarith [(abs_le.mp (approx g j)).2, bad j]
    nlinarith [mul_nonneg (show 0 ≤ -a - f g j by linarith)
                          (show 0 ≤ a - f g j by linarith)]
  have hprod : (∏ _j : I, a^2) ≤ ∏ j, (f g j)^2 :=
    Finset.prod_le_prod₀ (fun _ _ => sq_nonneg a) (fun j _ => bound j)
  rw [Finset.prod_const, Finset.card_univ] at hprod
  exact (not_lt_of_ge (hprod.trans (Finset.single_le_sum
    (f := fun t => ∏ j, (f t j)^2)
    (fun _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    (Finset.mem_univ g)))) win

/-- Decode the norm factorization without division. -/
theorem normEquation {p q s w a v : ℤ} (hq : 0 < q)
    (hs : p+s = 4*q*a) (hw : p+w = 4*q*v) (hn : s*w = p^2+4*q) :
    4*q*a*v = p*(a+v)+1 := by
  have prodEq : (4*q*a-p)*(4*q*v-p) = p^2+4*q := by
    rwa [show 4*q*a-p = s by linarith, show 4*q*v-p = w by linarith]
  apply mul_left_cancel₀ (show (4:ℤ)*q ≠ 0 by positivity)
  linarith

/-- The cleared unit fraction identity. -/
theorem triple {p q a v : ℤ} (h : 4*q*a*v = p*(a+v)+1) :
    let x := q*a
    let y := q*v
    let z := p*q*a*v
    4*x*y*z = p*(x*y+x*z+y*z) := by
  dsimp only
  linear_combination p*q^2*a*v*h

/-- The normalized mass at one target is at least 1/4 if the retained part is
at least 1/2 and at most n terms of magnitude at most 1/(4*n) are omitted.
We use a non-strict comparison and allow equality throughout. -/
theorem massFloor {I : Type} (B : Finset I) (f : I → ℝ) (head mass bound : ℝ)
    (inv : mass = head + ∑ h ∈ B, f h) (hh : 1/2 ≤ head)
    (tail : ∀ h ∈ B, |f h| ≤ bound)
    (budget : B.card * bound ≤ (1:ℝ)/4) : 1/4 ≤ mass := by
  have lb : (∑ _h ∈ B, -bound) ≤ ∑ h ∈ B, f h :=
    Finset.sum_le_sum (fun h hh' => (abs_le.mp (tail h hh')).1)
  rw [Finset.sum_const, nsmul_eq_mul] at lb
  linarith

/-- A positive semidefinite real form on the three frequencies 0, i, i+j
gives the determinant inequality, including the singular case. -/
theorem gramDet {a b c : ℝ}
    (psd : ∀ x y z : ℝ, 0 ≤ x^2 + y^2 + z^2 + 2*a*x*y + 2*b*y*z + 2*c*x*z) :
    a^2+b^2+c^2-2*a*b*c ≤ 1 := by
  have reduced (y z : ℝ) :
      0 ≤ (1-a^2)*y^2 + 2*(b-a*c)*y*z + (1-c^2)*z^2 := by
    convert psd (-(a*y+c*z)) y z using 1
    ring
  have ha : 0 ≤ 1-a^2 := by simpa using reduced 1 0
  rcases ha.eq_or_lt with h | h
  · have hr := reduced 1 (a*c-b)
    rw [← h] at hr
    have he : (b-a*c)^2 ≤ 0 := by
      nlinarith [sq_nonneg (c*(b-a*c))]
    nlinarith [show (1-a^2)*(1-c^2) = 0 by rw [← h, zero_mul]]
  · apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right _ h
    convert reduced (b-a*c) (a^2-1) using 1
    ring

/-- For three real Gram entries, (P) forces the signs to multiply to +1.
The input inequality is the nonnegative determinant of the Gram matrix. -/
theorem gramSign {a b c : ℝ}
    (gram : a^2+b^2+c^2-2*a*b*c ≤ 1)
    (strict : 1 < |a|^2+|b|^2+|c|^2+2 * |a| * |b| * |c|) : 0 < a*b*c := by
  by_contra! neg
  have eq : 2 * |a| * |b| * |c| = -2*a*b*c := by
    calc
      _ = 2 * |a*b*c| := by rw [abs_mul, abs_mul]; ring
      _ = _ := by rw [abs_of_nonpos neg]; ring
  rw [sq_abs, sq_abs, sq_abs, eq] at strict
  linarith

/-- Odd Fourier inversion is the hypothesis (inv). A positive mass larger
than the entire omitted odd mass certifies a hit, even in the presence
of an unknown antipodal count. -/
theorem oddPacket {I : Type} (A B : Finset I) (d : I → ℝ)
    {scale : ℝ} (hs : 0 < scale) (hit opposite : ℕ)
    (inv : scale * ((hit:ℝ)-opposite) = (∑ h ∈ A, d h) + (∑ h ∈ B, d h))
    (known : ∀ h ∈ A, 0 ≤ d h)
    (win : (∑ h ∈ B, |d h|) < ∑ h ∈ A, |d h|) : opposite < hit := by
  have lower : (∑ h ∈ B, -|d h|) ≤ ∑ h ∈ B, d h :=
    Finset.sum_le_sum (fun h _ => neg_abs_le _)
  rw [Finset.sum_neg_distrib] at lower
  have ha : (∑ h ∈ A, |d h|) = ∑ h ∈ A, d h :=
    Finset.sum_congr rfl (fun h hh => abs_of_nonneg (known h hh))
  rw [ha] at win
  by_contra! h
  have he : (hit:ℝ) ≤ opposite := by exact_mod_cast h
  linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr he)]

end ESC.NormSigns
