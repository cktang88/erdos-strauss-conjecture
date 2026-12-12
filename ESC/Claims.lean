module

public import ESC.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.PrimesCongruentOne

@[expose] public section

/-!
# Audit of two proposed routes to Erdős–Straus

Source versions and the connections between the formulas below and the proposals
are recorded in `research/Claims.md`. The obstructions concern these methods only.
-/

namespace ESC.Claims

/-! ## A fixed rectangle of offsets

The first two definitions follow Suro-One's `simple_proof.py` literally on
positive inputs. A success in the loop requires divisibility in `cell`.
-/

def startX (n i : ℕ) := max 1 ((n + 3) / 4) + i

def startY (n x j : ℕ) :=
  let r := 4 * x - n
  (n * x + r - 1) / r + 1 + j

def cell (n i j : ℕ) : Prop :=
  let x := startX n i
  let y := startY n x j
  (4 * x - n) * y - n * x ∣ n * x * y

def fallback (n : ℕ) : Prop :=
  let x := (n + 1) / 2
  let y := n * x
  Eqn n x y (n * y)

/-- Necessary condition for the algorithm with the two loop bounds set to B
to return a correct triple. The source sets B = 1000. -/
def possible (n B : ℕ) : Prop :=
  n % 4 = 0 ∨ (∃ i < B, ∃ j < B, cell n i j) ∨ fallback n

private def remD (i j : ℕ) := (4 * i + 3) * (j + 2) - (i + 1)

private theorem remD_gt (i j : ℕ) : (i + 1) * (j + 2) < remD i j := by
  apply Nat.lt_sub_iff_add_lt.mpr
  nlinarith

/-- A single cell misses the entire progression through 1. -/
private theorem cell_misses {n i j : ℕ}
    (hn : 1 ≤ n) (hm : n ≡ 1 [MOD 4 * ((4*i+3) * remD i j)]) :
    ¬ cell n i j := by
  let r := 4 * i + 3
  let D := remD i j
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hn).mp hm.symm
  have hnt : n = 4 * (r * D * t) + 1 := by
    change n - 1 = 4 * (r * D) * t at ht
    rw [Nat.mul_assoc 4] at ht
    omega
  let x := startX n i
  let y := startY n x j
  have hx : x = r * D * t + (i + 1) := by unfold x startX; omega
  have hr : 4 * x - n = r := by
    rw [hx, hnt]
    change 4 * (_ + _) - _ = 4 * i + 3
    omega
  let q := t * (4 * x + 1)
  have hnx : n * x = (i+1) + r * (D * q) := by
    calc
      n * x = x + 4 * (r * D * t) * x := by rw [hnt]; ring
      _ = _ := by unfold q; rw [hx]; ring
  have hy : y = D*q + (j + 2) := by
    have hdiv : (n * x + r - 1) / r = D*q + 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [hnx, Nat.add_mul, Nat.mul_comm (D*q) r]; omega
      · have hi : i < r := by unfold r; omega
        rw [hnx, Nat.add_mul (D*q + 1) 1 r, Nat.add_mul (D*q) 1 r, Nat.mul_comm (D*q) r]
        omega
    unfold y startY
    dsimp only
    rw [hr, hdiv]
    omega
  have hden : r * y - n * x = D := by
    rw [hy, hnx, Nat.mul_add]
    change _ = r * (j + 2) - (i + 1)
    omega
  have h1 : n * x ≡ i + 1 [MOD D] := by
    rw [hnx, Nat.mul_left_comm r D q]
    exact Nat.add_mul_mod_self_left _ _ _
  have h2 : y ≡ j + 2 [MOD D] := by
    rw [hy]
    exact Nat.mul_add_mod_self_left _ _ _
  intro h
  change (4 * x - n) * y - n * x ∣ n * x * y at h
  rw [hr, hden] at h
  have hsmall := ((h1.mul h2).dvd_iff (dvd_refl D)).mp h
  exact (remD_gt i j).not_ge (Nat.le_of_dvd (by positivity) hsmall)

/-- The last three assignments in the solver never work at a positive odd input. -/
theorem fallback_fails (t : ℕ) : ¬ fallback (2 * t + 1) := by
  have hx : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  unfold fallback Eqn
  dsimp only
  rw [hx]
  intro h
  have hlt : 0 < (2*t + 1)^2 * (t + 1)^2 * (4*t^2 + 6*t + 1) := by positivity
  linarith only [h, hlt]

/-- The modulus is intentionally simple. No factorial is evaluated. -/
def period (B : ℕ) :=
  840 * (Nat.factorial (4*B + 3) * Nat.factorial ((4*B + 3) * (B + 2)))

theorem period_pos (B : ℕ) : 0 < period B :=
  Nat.mul_pos (by decide) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

theorem progression_misses {n B : ℕ} (hn : 1 ≤ n) (hm : n ≡ 1 [MOD period B]) :
    ¬ possible n B := by
  have hm4 : n ≡ 1 [MOD 4] :=
    hm.of_dvd (dvd_mul_of_dvd_left (by decide : 4 ∣ 840) _)
  have h4 : n % 4 = 1 := hm4
  rintro (h | ⟨i, hi, j, hj, hc⟩ | hf)
  · omega
  · refine cell_misses hn (hm.of_dvd (Nat.mul_dvd_mul (by decide : 4 ∣ 840) ?_)) hc
    apply Nat.mul_dvd_mul
    · exact Nat.dvd_factorial (by omega) (by omega)
    · apply Nat.dvd_factorial (lt_trans (by positivity) (remD_gt i j))
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hn).mp hm4.symm
    rw [show n = 2 * (2 * t) + 1 by omega] at hf
    exact fallback_fails (2 * t) hf

/-- Every fixed loop limit fails on arbitrarily large primes in a Mordell class. -/
theorem missed_primes (B N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 840 = 1 ∧ ¬ possible p B := by
  obtain ⟨p, hp, hN, hm⟩ := Nat.exists_prime_gt_modEq_one N (period_pos B).ne'
  exact ⟨p, hN, hp, hm.of_dvd (Nat.dvd_mul_right 840 _), progression_misses hp.pos hm⟩

/-- Explicit genuinely solvable failures, using n = (4 * period B - 1)².
The triple splits the second term of 4/(4t+3)² into distinct unit fractions. -/
theorem missed_solvable (B : ℕ) :
    ∃ n > 2, Strict n ∧ ¬ possible n B := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (period_pos B).ne'
  let a := 4 * t + 3
  let x := (t + 1) * a
  let w := x * a
  have ha : 1 < a := by unfold a; omega
  have hx : 0 < x := by unfold x; positivity
  have hw : x < w := by simpa [w] using Nat.mul_lt_mul_of_pos_left ha hx
  have hn : 2 < a ^ 2 := by unfold a; nlinarith
  have hm : a^2 ≡ 1 [MOD period B] := by
    rw [ht]
    have he : a^2 = 1 + (t+1) * (8 * (2*t+1)) := by unfold a; ring
    rw [he]
    exact Nat.add_mul_mod_self_left _ _ _
  refine ⟨a ^ 2, hn, ⟨x, w+1, w*(w+1), hx, by omega, ?_, ?_⟩,
    progression_misses (by omega) hm⟩
  · simpa using Nat.mul_lt_mul_of_pos_right (show 1 < w by omega)
      (show 0 < w+1 by omega)
  · unfold Eqn w x a
    ring

/-! ## Suro-One README, Step 3 and Lemma 3.1 -/

/-- Every divisor of a product of primes congruent to 1 modulo 3
is itself congruent to 1 modulo 3. -/
private def onlyOne (m : ℕ) : Prop := ∀ d : ℕ, d ∣ m → d % 3 = 1

private theorem onlyOne.of_prime {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) : onlyOne p := by
  intro d hd
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · decide
  · exact h

private theorem onlyOne.mul {a b : ℕ} (ha : onlyOne a) (hb : onlyOne b) :
    onlyOne (a * b) := by
  intro d hd
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
  rw [Nat.mul_mod, ha u hu, hb v hv]

/-- README Step 3 fails at the first denominator of the Mordell prime 1201.
A later denominator works, so this is only an obstruction to the lemma. -/
theorem aurora_counterexample :
    let p : ℕ := 1201
    let x := (p + 3) / 4
    let r := 4 * x - p
    p.Prime ∧ p % 840 = 361 ∧ r = 3 ∧
    (¬ ∃ d : ℕ, d ∣ (p * x)^2 ∧ r ∣ d + p * x) ∧
    Eqn p 306 15980 172727820 := by
  have hp : Nat.Prime 1201 := by decide +kernel
  have h : onlyOne (1201 * (7 * 43)) :=
    (onlyOne.of_prime hp (by decide)).mul
      ((onlyOne.of_prime (by decide : Nat.Prime 7) (by decide)).mul
        (onlyOne.of_prime (by decide : Nat.Prime 43) (by decide)))
  refine ⟨hp, by decide, by decide, ?_, by unfold Eqn; decide⟩
  change ¬ ∃ d : ℕ, d ∣ (1201 * (7 * 43))^2 ∧ 3 ∣ d + 361501
  rintro ⟨d, hd, hm⟩
  rw [pow_two] at hd
  have := h.mul h d hd
  omega

/-- Saturation among *units*, weaker than coverage of all residue classes. -/
def saturated (p k : ℕ) : Prop :=
  ∀ u < k, Nat.Coprime u k → ∃ d : ℕ, d ∣ p * ((p+k)/4) ∧ d%k = u

-- Each x = 301+j is at most 600. Every factor pair of x has a member
-- below 25, so inspect both entries of each such pair and their p-multiples.
private theorem missing_unit :
    ∀ j : Fin 300, ∃ u : Fin 12, (u:ℕ) < 4*j.val + 3 ∧
    Nat.Coprime u (4*j.val+3) ∧
    ∀ d : Fin 25, d.val ∣ 301+j.val →
      d.val % (4*j.val+3) ≠ u.val ∧ (1201*d.val) % (4*j.val+3) ≠ u.val ∧
      ((301+j.val)/d.val) % (4*j.val+3) ≠ u.val ∧
      (1201*((301+j.val)/d.val)) % (4*j.val+3) ≠ u.val := by
  decide +kernel

/-- The same prime 1201 misses saturation in the sense of covering every
unit residue, for every shift k with integral (p+k)/4 in the proposed range. -/
theorem no_saturation :
    Nat.Prime 1201 ∧ 1201 % 4 = 1 ∧
      ¬ ∃ k : ℕ, 0 < k ∧ k < 1201 ∧ 4 ∣ 1201 + k ∧ saturated 1201 k := by
  have hp : Nat.Prime 1201 := by decide +kernel
  refine ⟨hp, by decide, ?_⟩
  rintro ⟨k, _, hlt, h4, h⟩
  let j : Fin 300 := ⟨k/4, by omega⟩
  have hj : k = 4*j.val+3 := by unfold j; dsimp; omega
  have hx : (1201+k)/4 = 301+j.val := by omega
  obtain ⟨u, hu, hu', hmiss⟩ := missing_unit j
  obtain ⟨d, hd, he⟩ := h u.val (by rw [hj]; exact hu) (by rw [hj]; exact hu')
  rw [hx] at hd
  rw [hj] at he
  have hm (z : ℕ) (hz : z ∣ 301+j.val) :
      z % (4*j.val+3) ≠ u.val ∧ (1201*z) % (4*j.val+3) ≠ u.val := by
    by_cases hsmall : z < 25
    · have hh := hmiss ⟨z,hsmall⟩ hz
      exact ⟨hh.1, hh.2.1⟩
    obtain ⟨w, hw⟩ := hz
    have hw0 : 0 < w := Nat.pos_of_mul_pos_left (by omega : 0 < z*w)
    have hwlt : w < 25 := by
      by_contra! hge
      have := Nat.mul_le_mul (le_of_not_gt hsmall) hge
      omega
    have hh := (hmiss ⟨w,hwlt⟩ ⟨z, hw.trans (Nat.mul_comm ..)⟩).2.2
    dsimp only at hh
    rwa [hw, Nat.mul_div_cancel _ hw0] at hh
  by_cases hpd : 1201 ∣ d
  · obtain ⟨z, rfl⟩ := hpd
    exact (hm z (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)).2 he
  · exact (hm d ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd)).1 he

/-! ## Dyachenko, arXiv:2511.07465v1, Theorem 9.21 and Proposition 9.25 -/

/-- The ED2 identity by itself forces at least one large coordinate. -/
theorem ed2_size {p b c δ : ℕ} (hb : 0 < b) (hd : 0 < δ)
    (h : 4 * b * c = p * δ + (b + c)) : p < 4 * b * c := by
  have hle := Nat.le_mul_of_pos_right p hd
  omega

/-- Relaxation of the simultaneous box and equation from Theorem 9.21(I)–(II).
Only two of the three upper bounds are needed here. -/
def smallBox (p : ℕ) (A : ℝ) : Prop :=
  ∃ b c δ : ℕ, 0 < b ∧ 0 < c ∧ 0 < δ ∧ 4 * b * c = p * δ + (b + c) ∧
    (b : ℝ) ≤ Real.log p ^ A ∧ (c : ℝ) ≤ Real.log p ^ A

/-- For every fixed real exponent, even this relaxation eventually becomes empty. -/
theorem no_smallBox (A : ℝ) : ∃ N : ℕ, ∀ p : ℕ, N ≤ p → ¬ smallBox p A := by
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A+A) (by norm_num : (0:ℝ) < 1)).def
      (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨m, hm⟩ := exists_nat_gt x
  refine ⟨m+2, ?_⟩
  rintro p hp ⟨b,c,δ,hb,_,hd,he,hb',hc'⟩
  have hp1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlog := hx p (hm.le.trans (by exact_mod_cast (show m ≤ p by omega)))
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < p),
      Real.rpow_add (Real.log_pos hp1)] at hlog
  have hbc := mul_le_mul hb' hc' (Nat.cast_nonneg c) ((Nat.cast_nonneg b).trans hb')
  have hs : (p:ℝ) < 4 * b * c := by exact_mod_cast ed2_size hb hd he
  linarith only [hs, hbc, (le_abs_self _).trans hlog]

/-- Both search restrictions can fail at the very same residual prime. -/
theorem simultaneous_misses (A : ℝ) (B N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 840 = 1 ∧ ¬ possible p B ∧ ¬ smallBox p A := by
  obtain ⟨m, hm⟩ := no_smallBox A
  obtain ⟨p, h, hp, hres, hfail⟩ := missed_primes B (max N m)
  exact ⟨p, by omega, hp, hres, hfail, hm p (by omega)⟩

/-- Proposition 9.25, with g = 2, b' = 1 and c' = 5.
Both intervals have width g / gcd(g,b'+c') = 1. -/
theorem empty_lattice_box :
    Nat.Coprime 1 2 ∧ Nat.Coprime 5 2 ∧ 2 / Nat.gcd 2 (1 + 5) = 1 ∧
    ¬ ∃ u v : ℤ, 1 ≤ u ∧ u < 2 ∧ 2 ≤ v ∧ v < 3 ∧ (2:ℤ) ∣ u * 1 + v * 5 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨u,v,h₁,h₂,h₃,h₄,h₅⟩
  omega

/-- The mod-p factor cannot hide in both normalized denominators.
Here `δ ∣ b*c` is the integrality of the first denominator a = b*c/δ. -/
private theorem ed2_coprime {p b c δ : ℕ} (hp : p.Prime) (hb : 0 < b) (hc : 0 < c)
    (hd : δ ∣ b*c) (h : 4 * b * c = p * δ + (b + c)) : p.Coprime (b.gcd c) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hpg
  have hpb := Nat.le_of_dvd hb (hpg.trans (Nat.gcd_dvd_left _ _))
  have hpc := Nat.le_of_dvd hc (hpg.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨a, ha⟩ := hd
  have hbc := Nat.mul_pos hb hc
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hbc)
  have he : 4*a*(b*c) = p*(b*c) + a*(b+c) := by
    linarith only [congrArg (fun m => m * a) h, congrArg (fun m => p * m) ha]
  have hpa : p < 4*a := by
    apply Nat.lt_of_mul_lt_mul_right (a := b*c)
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  have hpbc : p*(b+c) ≤ 2*(b*c) := by
    linarith only [Nat.mul_le_mul_right b hpc, Nat.mul_le_mul_right c hpb]
  have hineq : 4*a*p ≤ p*p + 2*a := by
    apply Nat.le_of_mul_le_mul_right _ hbc
    linarith only [Nat.mul_le_mul_left a hpbc, congrArg (fun m => p * m) he]
  have hpa' : p ≤ 2*a := by linarith only [hineq, Nat.mul_le_mul_right p hpa]
  have hp2 := hp.two_le
  linarith only [hineq, Nat.mul_le_mul_right p hpa', Nat.mul_le_mul_right a hp2, ha0]

/-- Corrected parameter bridge for any admissible ED2 row.
Writing g = gcd(b,c), the lattice gcd α = gcd(g,b/g+c/g) satisfies δ = g*α.
No assumption that α or the other factor is square-free is used. -/
theorem ed2_delta {p b c δ : ℕ} (hp : p.Prime) (hb : 0 < b) (hc : 0 < c)
    (hd : δ ∣ b*c) (h : 4 * b * c = p * δ + (b + c)) :
    let g := b.gcd c
    δ = g * Nat.gcd g (b/g + c/g) := by
  let g := b.gcd c
  have hgb : g ∣ b := Nat.gcd_dvd_left _ _
  have hgc : g ∣ c := Nat.gcd_dvd_right _ _
  have hs : δ ∣ b+c := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_left δ p)).mp
    rw [← h, Nat.mul_assoc]
    exact dvd_mul_of_dvd_right hd 4
  have hdg : δ ∣ g^2 := by
    unfold g
    rw [← Nat.pow_gcd_pow]
    apply Nat.dvd_gcd
    · apply (Nat.dvd_add_left hd).mp
      rw [pow_two, ← Nat.mul_add]
      exact dvd_mul_of_dvd_right hs b
    · apply (Nat.dvd_add_right hd).mp
      rw [pow_two, ← Nat.add_mul]
      exact dvd_mul_of_dvd_left hs c
  have hgp : p.Coprime (g^2) := (ed2_coprime hp hb hc hd h).pow_right 2
  have hg4 : g^2 ∣ 4 * b * c := by
    rw [pow_two, Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hgb hgc) 4
  calc
    δ = Nat.gcd (g^2) δ := (Nat.gcd_eq_right hdg).symm
    _ = Nat.gcd (g^2) (p * δ) := (hgp.gcd_mul_left_cancel_right δ).symm
    _ = Nat.gcd (g^2) (b+c) := by
      rw [show p * δ = 4*b*c - (b+c) by omega]
      exact Nat.gcd_sub_left_right_of_dvd _ (by omega) hg4
    _ = g * Nat.gcd g (b/g + c/g) := by
      rw [← Nat.gcd_mul_left g g (b/g + c/g), Nat.mul_add, Nat.mul_div_cancel' hgb,
        Nat.mul_div_cancel' hgc, pow_two]

/-- The corrected parameter, computable from the proposed two multiples alone. -/
def deltaOf (b c : ℕ) :=
  let g := b.gcd c
  g * Nat.gcd g (b/g + c/g)

theorem deltaOf_dvd (b c : ℕ) : deltaOf b c ∣ b*c := by
  let g := b.gcd c
  have hd : Nat.gcd g (b/g + c/g) ∣ g := Nat.gcd_dvd_left _ _
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (hd.trans (Nat.gcd_dvd_right _ _))

private theorem eqn_two_mul {a b c p : ℕ} (hp : 0 < p) :
    Eqn p a (b*p) (c*p) ↔ 4*a*b*c = p*(b*c) + a*(b+c) := by
  unfold Eqn
  constructor
  · intro h
    apply Nat.mul_left_cancel (Nat.mul_pos hp hp)
    linarith only [h]
  · intro h
    linarith only [congrArg (fun m => p * p * m) h]

/-- Exact feasibility test for a pair of multiples of p. This also handles p=2.
The equality on the right leaves no free parameter in the ED2 identity. -/
theorem ed2_iff {p b c : ℕ} (hp : p.Prime) (hb : 0 < b) (hc : 0 < c) :
    (∃ a > 0, Eqn p a (b*p) (c*p)) ↔ 4*b*c = p * deltaOf b c + (b+c) := by
  constructor
  · rintro ⟨a, ha, h⟩
    have he := (eqn_two_mul hp.pos).mp h
    have hbc : b+c ≤ 2*(b*c) := by
      linarith only [Nat.le_mul_of_pos_right b hc, Nat.le_mul_of_pos_left c hb]
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show b+c ≤ 4*b*c by linarith)
    have hbig : b*c < t := by linarith [Nat.mul_pos hb hc]
    have hprod : a*t = p*(b*c) := by
      linarith only [he, congrArg (fun m => a*m) ht]
    have hlt : a < p := Nat.lt_of_mul_lt_mul_right (a := b*c)
      (by rw [← hprod]; exact Nat.mul_lt_mul_of_pos_left hbig ha)
    have hpt : p ∣ t :=
      (hp.dvd_mul.mp (show p ∣ a*t by rw [hprod]; exact Nat.dvd_mul_right _ _)).resolve_left
        (fun hpa => hlt.not_ge (Nat.le_of_dvd ha hpa))
    obtain ⟨δ, rfl⟩ := hpt
    have hd : δ ∣ b*c :=
      ⟨a, Nat.mul_left_cancel hp.pos (by linarith only [hprod])⟩
    have he' : 4*b*c = p*δ + (b+c) := by omega
    have hδ : δ = deltaOf b c := ed2_delta hp hb hc hd he'
    rwa [← hδ]
  · intro h
    obtain ⟨a, ha⟩ := deltaOf_dvd b c
    have ha0 := Nat.pos_of_mul_pos_left (ha ▸ Nat.mul_pos hb hc : 0 < deltaOf b c * a)
    refine ⟨a, ha0, (eqn_two_mul hp.pos).mpr ?_⟩
    linarith only [congrArg (fun m => a*m) h, congrArg (fun m => p*m) ha]

/-- A simple compatibility diagnostic using the P=17 row of the external α audit. -/
theorem parameter_mismatch :
    Nat.Prime 17 ∧ Eqn 17 5 (2*17) (10*17) ∧
    let g := Nat.gcd 2 10
    let α := Nat.gcd g (2/g + 10/g)
    deltaOf 2 10 = 4 ∧ α * (g/α)^2 ≠ deltaOf 2 10 := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold Eqn
    decide
  · unfold deltaOf
    decide

end ESC.Claims
