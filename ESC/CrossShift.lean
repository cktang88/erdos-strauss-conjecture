module

public import ESC.Basic
public import ESC.Completion

/-!
A Type II certificate, its exact transpose criterion, and a counterexample to
restricting the search to certificates valid in both directions.
See research/CrossShift.md for the literature and the interpretation of the indices.
-/

@[expose] public section

namespace ESC.CrossShift

/-- For `p = 4M+1`, the first denominator is `M+h`, the second is `p*j`.
The balance equation is symmetric in `h,j`, but its divisibility condition is not. -/
structure Cert (M h j d : ℕ) : Prop where
  offset : 0 < h
  factor : 0 < j
  excess : 0 < d
  balance : 4 * h * j = M + h + j + d
  divides : d ∣ j^2

variable {M h j d k : ℕ}

/-- Remove the two factors of `p` and cancel the terms containing `4M`. -/
private theorem reduced :
    Eqn (4*M+1) (M+h) ((4*M+1)*j) ((4*M+1)*k) ↔
    4*h*j*k = (M+h+j)*k + (M+h)*j := by
  have hp : 0 < (4*M+1)^2 := by positivity
  have remove (p x : ℕ) (hp' : 0 < p^2) :
      Eqn p x (p*j) (p*k) ↔ 4*x*j*k = p*j*k + x*(j+k) := by
    unfold Eqn
    rw [show 4*x*(p*j)*(p*k) = p^2*(4*x*j*k) by ring,
      show p*(x*(p*j)+x*(p*k)+p*j*(p*k)) = p^2*(p*j*k+x*(j+k)) by ring]
    exact ⟨Nat.eq_of_mul_eq_mul_left hp', fun e => congrArg (p^2 * ·) e⟩
  rw [remove _ _ hp]
  constructor <;> intro e <;> linarith only [e]

private theorem first_sq (b : 4*h*j = M+h+j+d) (u : d ∣ (M+h)*j) :
    d ∣ (M+h)^2 := by
  apply (Nat.dvd_add_left (Nat.dvd_add u (Nat.dvd_mul_right d (M+h)))).mp
  rw [show (M+h)^2 + ((M+h)*j + d*(M+h)) = 4*h*((M+h)*j) by
    linarith only [congrArg (· * (M+h)) b]]
  exact dvd_mul_of_dvd_right u _

theorem Cert.dvd_product (c : Cert M h j d) : d ∣ (M+h)*j := by
  apply (Nat.dvd_add_left (Nat.dvd_add c.divides (Nat.dvd_mul_right d j))).mp
  rw [show (M+h)*j + (j^2 + d*j) = 4*h*j^2 by
    linarith only [congrArg (· * j) c.balance]]
  exact dvd_mul_of_dvd_right c.divides _

/-- Construct the remaining denominator, with its exact defining equation. -/
theorem Cert.complete (c : Cert M h j d) :
    ∃ k : ℕ, 0 < k ∧ (M+h)*j = d*k ∧
      Eqn (4*M+1) (M+h) ((4*M+1)*j) ((4*M+1)*k) := by
  obtain ⟨k, e⟩ := c.dvd_product
  have hx : 0 < M+h := Nat.add_pos_right M c.offset
  have hk : 0 < k := by
    have hpos := Nat.mul_pos hx c.factor
    by_contra! hz
    rw [show k = 0 by omega, mul_zero] at e
    omega
  exact ⟨k, hk, e, reduced.mpr (by rw [c.balance, add_mul, ← e])⟩

theorem Cert.sol (c : Cert M h j d) : Sol (4*M+1) := by
  obtain ⟨k, hk, _, he⟩ := c.complete
  have hh := c.offset
  have hj := c.factor
  exact ⟨_, _, _, by positivity, by positivity, by positivity, he⟩

/-- Conversely, recover the certificate from any such Type II completion.
No ordering of the two multiples of p is needed. -/
theorem characterize (hp : (4*M+1).Prime) (hx : ¬ (4*M+1) ∣ M+h)
    (hh : 0 < h) (hj : 0 < j) :
    (∃ k : ℕ, 0 < k ∧ Eqn (4*M+1) (M+h) ((4*M+1)*j) ((4*M+1)*k)) ↔
    ∃ d : ℕ, Cert M h j d := by
  constructor
  · rintro ⟨k, hk, he⟩
    have e := reduced.mp he
    have hpos : 0 < (M+h)*j := by positivity
    have hlt : M+h+j < 4*h*j := Nat.lt_of_mul_lt_mul_right (a := k) (by omega)
    obtain ⟨d, b⟩ := Nat.exists_eq_add_of_le hlt.le
    have hd : 0 < d := by omega
    rw [b, add_mul] at e
    have u : d ∣ (M+h)*j := ⟨k, (Nat.add_left_cancel e).symm⟩
    have hpd : ¬ (4*M+1) ∣ d :=
      fun hdiv => hx (hp.dvd_of_dvd_pow (Nat.dvd_trans hdiv (first_sq b u)))
    refine ⟨d, hh, hj, hd, b, ?_⟩
    apply (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left (Nat.dvd_add u (Nat.dvd_mul_right d j))).mp
    rw [show (4*M+1)*j^2 + ((M+h)*j+d*j) = 4*j*((M+h)*j) by
      linarith only [congrArg (· * j) b]]
    exact dvd_mul_of_dvd_right u _
  · rintro ⟨d, c⟩
    obtain ⟨k, hk, _, e⟩ := c.complete
    exact ⟨k, hk, e⟩

private theorem sq_remainder {a b : ℕ} (hab : d ∣ (a+b)^2) (ha : d ∣ a^2) :
    d ∣ b^2 := by
  have mixed : d ∣ (a+b)*a := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [pow_two d, mul_pow]
    exact Nat.mul_dvd_mul hab ha
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right mixed 2)).mp
  rw [show b^2 + 2*((a+b)*a) = (a+b)^2 + a^2 by ring]
  exact Nat.dvd_add hab ha

/-- Exact criterion for swapping the shift and the multiplier in a certificate. -/
theorem Cert.transpose_iff (c : Cert M h j d) : Cert M j h d ↔ d ∣ M^2 := by
  have hsum := first_sq c.balance c.dvd_product
  constructor
  · intro ct
    rw [Nat.add_comm M h] at hsum
    exact sq_remainder hsum ct.divides
  · intro hm
    exact ⟨c.factor, c.offset, c.excess, by linarith only [c.balance],
      sq_remainder hsum hm⟩

/-- A failed earlier shift rules out every later certificate pointing back to it
whose excess divides the square of M. -/
theorem Cert.of_failed_transpose (c : Cert M h j d)
    (fail : ¬ ∃ a b : ℕ, Cert M j a b) : ¬ d ∣ M^2 :=
  fun hm => fail ⟨h, d, c.transpose_iff.mpr hm⟩


/-- Search only the smaller of the two indices in the reversible case. -/
def ReversibleSearch (M : ℕ) : Prop :=
  ∃ h d : ℕ, 0 < h ∧ 3*h^2 ≤ M+2*h ∧ 0 < d ∧ d ∣ h^2 ∧ d ∣ M^2 ∧
    (4*h-1) ∣ M+h+d

private theorem smaller_index (c : Cert M h j d) (ct : Cert M j h d) (o : h ≤ j) :
    ReversibleSearch M := by
  have hh := c.offset
  have hd := Nat.le_of_dvd (by positivity : 0 < h^2) ct.divides
  have bound : 3*h^2 ≤ M+2*h := by
    have hh' : 1 ≤ 4*h := by omega
    have mono := Nat.mul_le_mul_left (4*h-1) o
    have eq := Nat.sub_add_cancel hh'
    linarith only [c.balance, hd, mono, congrArg (· * h) eq, congrArg (· * j) eq]
  refine ⟨h, d, hh, bound, c.excess, ct.divides, c.transpose_iff.mp ct, j, ?_⟩
  rw [Nat.sub_mul, one_mul, c.balance]
  omega

/-- The bound and congruence give a complete finite test for the restricted
family. The converse reconstructs both orientations, even without primality. -/
theorem reversible_iff :
    (∃ h j d : ℕ, Cert M h j d ∧ Cert M j h d) ↔ ReversibleSearch M := by
  constructor
  · rintro ⟨h, j, d, c, ct⟩
    rcases le_total h j with o | o
    · exact smaller_index c ct o
    · exact smaller_index ct c o
  · rintro ⟨h, d, hh, _, hd, hh2, hm2, j, eq⟩
    have hj : 0 < j := by
      by_contra! hz
      rw [show j = 0 by omega, mul_zero] at eq
      omega
    have bal : 4*h*j = M+h+j+d := by
      have hw : 4*h = 4*h - 1 + 1 := by omega
      rw [hw, add_mul, ← eq, one_mul]
      omega
    have c : Cert M j h d := ⟨hj, hh, hd, by linarith only [bal], hh2⟩
    exact ⟨j, h, d, c, c.transpose_iff.mpr hm2⟩

theorem ReversibleSearch.sol (r : ReversibleSearch M) : Sol (4*M+1) := by
  obtain ⟨_, _, _, c, _⟩ := reversible_iff.mpr r
  exact c.sol

/-- The explicit recursion avoids repeated kernel normalization of Fin witnesses. -/
private def forallPos (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && forallPos f n

private theorem forallPos_use {n i : ℕ} {f : ℕ → Bool} (ok : forallPos f n = true)
    (hi : 0 < i) (le : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [forallPos, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact ok.1
    · exact ih ok.2 (Nat.le_of_lt_succ lt)

private theorem small_check :
    forallPos (fun h => forallPos (fun d =>
      decide (¬ (d ∣ h^2 ∧ d ∣ 630^2 ∧ (4*h-1) ∣ 630+h+d))) (h^2)) 14 = true := by
  decide +kernel

/-- Even among the six residual classes there is a prime with Type II solutions
but no Type II certificate reversible in this sense, regardless of search depth. -/
theorem obstruction_2521 :
    Nat.Prime 2521 ∧ Mordell 2521 ∧ Cert 630 6 28 8 ∧ Sol 2521 ∧
    ¬ ∃ h j d : ℕ, Cert 630 h j d ∧ Cert 630 j h d := by
  have c : Cert 630 6 28 8 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨by norm_num, by unfold Mordell; decide, c, c.sol, ?_⟩
  intro two
  obtain ⟨h, d, hh, bound, hd, hh2, hm2, div⟩ := reversible_iff.mp two
  have hu : h < 15 := by
    by_contra! he
    nlinarith only [bound, he]
  have du := Nat.le_of_dvd (by positivity : 0 < h^2) hh2
  have first := forallPos_use small_check hh (by omega)
  have ok := forallPos_use first hd du
  exact of_decide_eq_true ok ⟨hh2, hm2, div⟩


/-! ## The Type I target

Here the balance loses the term M. Transposing is dramatically more restrictive.
-/

/-- With x = M+h and c = 4h−1, the Type I condition c ∣ 4d+1
amounts to (4h−1)(4j−1) = 4d+1. -/
structure CertI (M h j d : ℕ) : Prop where
  offset : 0 < h
  factor : 0 < j
  excess : 0 < d
  balance : 4*h*j = h+j+d
  divides : d ∣ (M+h)^2

variable {y : ℕ}

private theorem reduce_I :
    Eqn (4*M+1) (M+h) y ((4*M+1)*k) ↔
    4*(M+h)*y*(k+M) = (4*M+1)*((M+h)*y+(M+h)*k+y*k) := by
  have rem (p x : ℕ) (hp : 0 < p) :
      Eqn p x y (p*k) ↔ 4*x*y*k = x*y+x*(p*k)+y*(p*k) := by
    unfold Eqn
    rw [show 4*x*y*(p*k) = p*(4*x*y*k) by ring]
    exact ⟨Nat.eq_of_mul_eq_mul_left hp, fun e => congrArg (p * ·) e⟩
  rw [rem _ _ (by positivity)]
  constructor <;> intro e <;> linarith only [e]

private theorem reduce_I_mul (hk : k+M = (4*M+1)*j) :
    Eqn (4*M+1) (M+h) y ((4*M+1)*k) ↔
    4*h*j*y = (h+j)*y + (M+h)*k := by
  rw [reduce_I, hk, show 4*(M+h)*y*((4*M+1)*j) = (4*M+1)*(4*(M+h)*j*y) by ring]
  have hp : 0 < 4*M+1 := by positivity
  rw [show ∀ a b : ℕ, (4*M+1)*a = (4*M+1)*b ↔ a = b from
    fun _ _ => ⟨Nat.eq_of_mul_eq_mul_left hp, fun e => congrArg ((4*M+1) * ·) e⟩]
  constructor <;> intro e <;> linarith only [e, congrArg (· * y) hk]

/-- The Type I certificate also gives the actual denominator reconstruction.
Here k = p*j−M and y = (M+h)*k/d. -/
theorem CertI.complete (c : CertI M h j d) :
    ∃ y k : ℕ, 0 < y ∧ 0 < k ∧ k+M = (4*M+1)*j ∧ (M+h)*k = d*y ∧
      Eqn (4*M+1) (M+h) y ((4*M+1)*k) := by
  have hh := c.offset
  have hj := c.factor
  have hk' : M < (4*M+1)*j := by
    have : 1 ≤ j := hj
    linarith only [Nat.mul_le_mul_left (4*M+1) this, Nat.zero_le M]
  obtain ⟨k, ek⟩ := Nat.exists_eq_add_of_le hk'.le
  have hk : 0 < k := by omega
  have keq : k+M = (4*M+1)*j := by omega
  have div : d ∣ (M+h)*k := by
    apply (Nat.dvd_add_left (Nat.dvd_add c.divides (Nat.dvd_mul_right d (M+h)))).mp
    rw [show (M+h)*k+((M+h)^2+d*(M+h)) = 4*j*(M+h)^2 by
      linarith only [congrArg (· * (M+h)) c.balance, congrArg (· * (M+h)) keq]]
    exact dvd_mul_of_dvd_right c.divides _
  obtain ⟨y, ey⟩ := div
  have hy : 0 < y := Nat.pos_of_mul_pos_left (show 0 < d*y by rw [← ey]; positivity)
  exact ⟨y, k, hy, hk, keq, ey, (reduce_I_mul keq).mpr (by rw [c.balance, add_mul, ← ey])⟩

theorem CertI.sol (c : CertI M h j d) : Sol (4*M+1) := by
  obtain ⟨y, k, hy, hk, _, _, e⟩ := c.complete
  have hh := c.offset
  exact ⟨_, _, _, by positivity, hy, by positivity, e⟩

/-- Recover the Type I indices from a decomposition in which x,y are both
coprime to the prime and the last denominator is p*k. -/
theorem recover_I (hp : (4*M+1).Prime) (hx : ¬ (4*M+1) ∣ M+h) (hy : ¬ (4*M+1) ∣ y)
    (hh : 0 < h) (hk : 0 < k)
    (e : Eqn (4*M+1) (M+h) y ((4*M+1)*k)) :
    ∃ j d : ℕ, CertI M h j d ∧ k+M = (4*M+1)*j ∧ (M+h)*k = d*y := by
  have he := reduce_I.mp e
  have hm : 0 < M := by have := hp.two_le; omega
  have h4 : ¬ 4*M+1 ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hdv : 4*M+1 ∣ k+M := by
    have z : (4*M+1) ∣ 4*(M+h)*y*(k+M) := ⟨_, he⟩
    have nprod : ¬ 4*M+1 ∣ 4*(M+h)*y :=
      fun a => (hp.dvd_mul.mp a).elim (fun b => (hp.dvd_mul.mp b).elim h4 hx) hy
    exact (hp.dvd_mul.mp z).resolve_left nprod
  obtain ⟨j, ej⟩ := hdv
  have hj : 0 < j := Nat.pos_of_mul_pos_left (show 0 < (4*M+1)*j by rw [← ej]; positivity)
  have ee := (reduce_I_mul ej).mp e
  have lt : h+j < 4*h*j := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    rw [ee]
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨d, b⟩ := Nat.exists_eq_add_of_le lt.le
  have hd : 0 < d := by omega
  rw [b, add_mul] at ee
  have prod := (Nat.add_left_cancel ee).symm
  refine ⟨j, d, ⟨hh, hj, hd, b, ?_⟩, ej, prod⟩
  have div : d ∣ (M+h)*k := ⟨y, prod⟩
  apply (Nat.dvd_add_left (Nat.dvd_add div (Nat.dvd_mul_right d ((4*M+1)*(M+h))))).mp
  have eq : 4*h*k = (M+h)+k+(4*M+1)*d := by
    linarith only [congrArg (· * (4*M+1)) b, congrArg (· * (4*h)) ej, ej]
  rw [show (M+h)^2+((M+h)*k + d*((4*M+1)*(M+h))) = 4*h*((M+h)*k) by
    linarith only [congrArg (· * (M+h)) eq]]
  exact dvd_mul_of_dvd_right div _

/-- Vieta descent for a positive parameter t. The equation has the second
root r = h(h+t)/j, a *positive* integer strictly below h. -/
private theorem descent (h j t : ℕ) (hh : 0 < h) (hlt : h < j) (ht : 0 < t)
    (eq : j^2 + h^2 + t*(h+j) = (4*t+2)*h*j) : False := by
  have b : t+j < (4*t+2)*h := by
    apply Nat.lt_of_mul_lt_mul_right (a := j)
    linarith only [eq, show 0 < h*(h+t) by positivity]
  obtain ⟨r, er⟩ := Nat.exists_eq_add_of_le b.le
  have prod : r*j = h*(h+t) := by
    rw [er] at eq
    linarith only [eq]
  have hr : 0 < r := Nat.pos_of_mul_pos_right (show 0 < r*j by rw [prod]; positivity)
  have bound : r < h := by
    by_contra! large
    have nonneg : h*j + h*r ≤ h^2 + r*j := by nlinarith only [large, hlt]
    have strict : 2*t*h < 4*t*h^2 := by
      have hx : 2 < 4*h := by omega
      linarith only [Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos ht hh)]
    linarith only [prod, nonneg, strict, congrArg (· * h) er]
  exact descent r h t hr bound ht (by
    linarith only [prod, congrArg (· * r) er])
termination_by h

private theorem no_increase (c : CertI M h j d) (ct : CertI M j h d)
    (lt : h < j) : False := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le lt.le
  have hpos : 0 < e := by omega
  have hd : d ∣ e^2 := sq_remainder
    (by rw [Nat.add_assoc, ← he]; exact ct.divides) c.divides
  obtain ⟨t, ht⟩ := hd
  have tp : 0 < t := Nat.pos_of_mul_pos_left (show 0 < d*t by rw [← ht]; positivity)
  apply descent h j t c.offset lt tp
  have hs : j^2 + h^2 = 2*h*j + e^2 := by rw [he]; ring
  linarith only [hs, ht, congrArg (· * t) c.balance]

/-- A Type I certificate at two transposed indices always lies on the diagonal,
even without primality or a bound on the indices. -/
theorem CertI.transpose_iff (c : CertI M h j d) : CertI M j h d ↔ h = j := by
  constructor
  · intro ct
    exact le_antisymm (le_of_not_gt (no_increase ct c)) (le_of_not_gt (no_increase c ct))
  · rintro rfl
    exact c

/-- A single search predicate for both branches. -/
def EitherCert (M h j d : ℕ) : Prop := Cert M h j d ∨ CertI M h j d

private theorem get_indices (hp : (4*M+1).Prime) (hx : ¬ (4*M+1) ∣ M+h)
    (hh : 0 < h) (hy : 0 < y) (hk : 0 < k) (e : Eqn (4*M+1) (M+h) y ((4*M+1)*k)) :
    ∃ j d : ℕ, EitherCert M h j d := by
  by_cases hd : 4*M+1 ∣ y
  · obtain ⟨j, rfl⟩ := hd
    obtain ⟨d, c⟩ := (characterize hp hx hh (Nat.pos_of_mul_pos_left hy)).mp ⟨k, hk, e⟩
    exact ⟨j, d, .inl c⟩
  · obtain ⟨j, d, c, _, _⟩ := recover_I hp hx hd hh hk e
    exact ⟨j, d, .inr c⟩

/-- Complete finite search in the two coordinate systems. In the disjunction
the indices need only be tried in one orientation when d divides M² and
the Type II balance holds. -/
theorem sol_iff_certificates (hp : (4*M+1).Prime) :
    Sol (4*M+1) ↔ ∃ h j d : ℕ, h ≤ M ∧ d ≤ (M+h)^2 ∧ 3*j ≤ M+h+d ∧ EitherCert M h j d := by
  constructor
  · intro hs
    have hm : 0 < M := by have := hp.two_le; omega
    have ho : 2 < 4*M+1 := by omega
    obtain ⟨x, xl, xu, branch⟩ := (sol_iff_branch_short hp ho (by omega)).mp hs
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ x by omega)
    have hh : 0 < h := by omega
    have hx : ¬ 4*M+1 ∣ M+h := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h4 : ¬ 4*M+1 ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    obtain ⟨y,z,hy,hz,e⟩ := (completes_iff_branch hp ho xl (by omega)).mpr branch
    have dv : 4*M+1 ∣ 4*(M+h)*y*z := ⟨_, e⟩
    have cert : ∃ j d : ℕ, EitherCert M h j d := by
      rcases hp.dvd_mul.mp dv with a | b
      · have dy := (hp.dvd_mul.mp a).resolve_left
          (fun w => (hp.dvd_mul.mp w).elim h4 hx)
        obtain ⟨k, rfl⟩ := dy
        apply get_indices hp hx hh hz (Nat.pos_of_mul_pos_left hy)
        unfold Eqn at e ⊢
        linarith only [e]
      · obtain ⟨k, rfl⟩ := b
        exact get_indices hp hx hh hy (Nat.pos_of_mul_pos_left hz) e
    obtain ⟨j, d, c⟩ := cert
    refine ⟨h, j, d, by omega, ?_, ?_, c⟩
    · apply Nat.le_of_dvd (by positivity)
      exact c.elim (fun z => first_sq z.balance z.dvd_product) CertI.divides
    · have low := Nat.mul_le_mul_right j (show 4 ≤ 4*h by omega)
      rcases c with c | c
      · linarith only [low, c.balance]
      · linarith only [low, c.balance, Nat.zero_le M]
  · rintro ⟨_, _, _, _, _, _, c⟩
    exact c.elim Cert.sol CertI.sol

private theorem diagonal_bound (c : CertI M h h d) : h ≤ M := by
  by_contra! high
  have hh := c.offset
  have le := Nat.le_of_dvd (by positivity : 0 < (M+h)^2) c.divides
  have b := Nat.mul_self_le_mul_self (show M+h+1 ≤ 2*h by omega)
  linarith only [b, c.balance, le, Nat.zero_le M]

set_option maxRecDepth 4096 in
private theorem diagonal_check :
    ∀ h : Fin 631, 0 < h.val → ¬ 2*h.val*(2*h.val-1) ∣ (630+h.val)^2 := by
  decide +kernel

/-- At p = 2521 no fixed d works in both directions, even when the branch
is allowed to change and no cutoff at all is imposed on the parameters. -/
theorem no_transpose_2521 :
    ¬ ∃ h j d : ℕ, EitherCert 630 h j d ∧ EitherCert 630 j h d := by
  rintro ⟨h, j, d, c, ct⟩
  rcases c with c | c <;> rcases ct with ct | ct
  · exact obstruction_2521.2.2.2.2 ⟨h, j, d, c, ct⟩
  · linarith only [c.balance, ct.balance]
  · linarith only [c.balance, ct.balance]
  · obtain rfl := c.transpose_iff.mp ct
    have hh := c.offset
    have hbound := diagonal_bound c
    have eq : 2*h*(2*h-1) = d := by
      rw [Nat.mul_sub, mul_one, Nat.sub_eq_iff_eq_add (by
        linarith only [c.balance, Nat.zero_le d])]
      linarith only [c.balance]
    apply diagonal_check ⟨h, Nat.lt_succ_of_le hbound⟩ hh
    change 2*h*(2*h-1) ∣ (630+h)^2
    rw [eq]
    exact c.divides

/-- Unlike a Type I first denominator, the Type II one is bounded even
without first sorting the denominators. -/
theorem Cert.offset_le (c : Cert M h j d) : h ≤ M := by
  obtain ⟨k, hk, _, e⟩ := c.complete
  have hj := c.factor
  have red := reduced.mp e
  have a := Nat.le_mul_of_pos_right ((M+h)*j) hk
  have b := Nat.le_mul_of_pos_right ((M+h)*k) hj
  have bound : 4*h ≤ 2*(M+h)+1 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hj hk)
    linarith only [red, a, b]
  omega

private def mixedTest (h j : ℕ) : Bool :=
  let x := 630+h
  let c := 4*h-1
  let d := c*j-x
  let k := x*j/d
  decide (0 < d ∧ d ∣ j^2) &&
    (decide (c*j-h ∣ (630+j)^2) || decide (c*k-h ∣ (630+k)^2))

set_option maxRecDepth 4096 in
private theorem finite_mixed :
    forallPos (fun h => forallPos (fun j => !mixedTest h j) (2*(630+h)/(4*h-1))) 630 = true := by
  decide +kernel

private theorem both_orientations (c : Cert 630 h j d) (hk : 0 < k)
    (prod : (630+h)*j = d*k) (hjk : j ≤ k) :
    (¬ (4*h-1)*j-h ∣ (630+j)^2) ∧ (¬ (4*h-1)*k-h ∣ (630+k)^2) := by
  have dx : d ≤ 630+h := by
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [← prod]
    exact Nat.mul_le_mul_left _ hjk
  have bal : (4*h-1)*j = 630+h+d := by
    rw [Nat.sub_mul, one_mul, c.balance]
    omega
  have up : j ≤ 2*(630+h)/(4*h-1) := by
    rw [Nat.le_div_iff_mul_le (by have := c.offset; omega), Nat.mul_comm j, bal]
    omega
  have a := forallPos_use finite_mixed c.offset c.offset_le
  have b := forallPos_use a c.factor up
  have kEq : (630+h)*j/d = k := by rw [prod, Nat.mul_div_cancel_left _ c.excess]
  unfold mixedTest at b
  simp only [show (4*h-1)*j-(630+h) = d by omega, kEq, c.excess, c.divides,
    and_self, decide_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at b
  exact b

private theorem mixed_impossible {e : ℕ} (c : Cert 630 h j d) (ci : CertI 630 j h e) :
    False := by
  obtain ⟨k, hk, prod, eq⟩ := c.complete
  have div : (4*h-1)*j-h ∣ (630+j)^2 := by
    have v : 4*h*j = h+j+e := by linarith only [ci.balance]
    rw [Nat.sub_mul, one_mul, v, show h+j+e-j-h = e by omega]
    exact ci.divides
  rcases le_total j k with le | le
  · exact (both_orientations c hk prod le).1 div
  · have hx : ¬ 4*630+1 ∣ 630+h :=
      Nat.not_dvd_of_pos_of_lt (by omega) (by have := c.offset_le; omega)
    obtain ⟨d', c'⟩ := (characterize obstruction_2521.1 hx c.offset hk).mp
      ⟨j, c.factor, by unfold Eqn at eq ⊢; linarith only [eq]⟩
    have red := reduced.mp (show
        Eqn (4*630+1) (630+h) ((4*630+1)*k) ((4*630+1)*j) by
      unfold Eqn at eq ⊢; linarith only [eq])
    rw [c'.balance, add_mul] at red
    exact (both_orientations c' c.factor (Nat.add_left_cancel red).symm le).2 div

/-- The obstruction persists even if the return certificate uses a different
excess and the opposite branch. The prime still has a concrete solution. -/
theorem no_reverse_2521 :
    ¬ ∃ h j d e : ℕ, EitherCert 630 h j d ∧ EitherCert 630 j h e := by
  rintro ⟨h,j,d,e,c,ct⟩
  rcases c with c | c <;> rcases ct with ct | ct
  · have : d = e := by linarith only [c.balance, ct.balance]
    subst e
    exact no_transpose_2521 ⟨h,j,d,.inl c,.inl ct⟩
  · exact mixed_impossible c ct
  · exact mixed_impossible ct c
  · have : d = e := by linarith only [c.balance, ct.balance]
    subst e
    exact no_transpose_2521 ⟨h,j,d,.inr c,.inr ct⟩

end ESC.CrossShift
