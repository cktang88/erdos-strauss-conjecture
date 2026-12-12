module

public import ESC.Basic

@[expose] public section

/-!
# Repeated denominators

A repeated term for odd input has even denominator. Combining those terms
gives the classical two-term problem, which can be solved exactly.
See `research/Distinct.md` for sources and the connection to Erdős 242.
-/

namespace ESC

/-- A repeated denominator, written last by symmetry. -/
def Repeated (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Eqn n x y y

/-- The cleared equation for a decomposition of 4/n into two unit fractions. -/
def TwoTerms (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 4 * a * b = n * (a + b)

/-- A repetition can always be replaced by a two-term representation.
For even n, take both denominators equal to n/2. -/
theorem repeated_iff_twoTerms {n : ℕ} (hn : 0 < n) : Repeated n ↔ TwoTerms n := by
  constructor
  · rintro ⟨x, y, hx, hy, e⟩
    by_cases he : 2 ∣ n
    · obtain ⟨k, rfl⟩ := he
      exact ⟨k, k, by omega, by omega, by ring⟩
    have h : 4 * x * y = n * (2 * x + y) := by
      apply Nat.eq_of_mul_eq_mul_right hy
      exact e.trans (by ring)
    have hd : 2 ∣ n * (2 * x + y) := ⟨2 * x * y, by rw [← h]; ring⟩
    have hy2 : 2 ∣ y :=
      (Nat.dvd_add_iff_right (dvd_mul_right 2 x)).mpr
        ((Nat.prime_two.dvd_mul.mp hd).resolve_left he)
    obtain ⟨b, rfl⟩ := hy2
    refine ⟨x, b, hx, by omega, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    calc
      2 * (4 * x * b) = 4 * x * (2 * b) := by ring
      _ = n * (2 * x + 2 * b) := h
      _ = 2 * (n * (x + b)) := by ring
  · rintro ⟨a, b, ha, hb, e⟩
    refine ⟨a, 2 * b, ha, by omega, ?_⟩
    unfold Eqn
    calc
      4 * a * (2 * b) * (2 * b) = 4 * b * (4 * a * b) := by ring
      _ = n * (a * (2 * b) + a * (2 * b) + 2 * b * (2 * b)) := by rw [e]; ring

private theorem split_larger {n a b : ℕ} (hn : 2 < n) (ha : 0 < a) (hab : a ≤ b)
    (e : 4 * a * b = n * (a + b)) : Strict n := by
  have hb : 1 < b := by
    by_contra h
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    omega
  refine ⟨a, b + 1, b * (b + 1), ha, by omega, ?_, ?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_right hb (show 0 < b + 1 by omega)
  · unfold Eqn
    calc
      4 * a * (b + 1) * (b * (b + 1)) = 4 * a * b * (b + 1)^2 := by ring
      _ = n * (a * (b + 1) + a * (b * (b + 1)) + (b + 1) * (b * (b + 1))) := by
        rw [e]; ring

theorem strict_of_twoTerms {n : ℕ} (hn : 2 < n) (h : TwoTerms n) : Strict n := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  rcases le_total a b with hab | hba
  · exact split_larger hn ha hab e
  · exact split_larger hn hb hba (by rw [mul_right_comm, add_comm]; exact e)

private theorem Eqn.exchange12 {n x y z : ℕ} (e : Eqn n x y z) : Eqn n y x z := by
  unfold Eqn at e ⊢
  convert e using 1 <;> ac_rfl

private theorem Eqn.exchange23 {n x y z : ℕ} (e : Eqn n x y z) : Eqn n x z y := by
  unfold Eqn at e ⊢
  convert e using 1 <;> ac_rfl

/-- Reorder the triple or identify a repetition, preserving its actual values. -/
theorem strict_or_repeated {n : ℕ} (hs : Sol n) : Strict n ∨ Repeated n := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := hs
  by_cases hxy : x = y
  · subst y
    exact Or.inr ⟨z, x, hz, hx, e.exchange23.exchange12⟩
  by_cases hxz : x = z
  · subst z
    exact Or.inr ⟨y, x, hy, hx, e.exchange12⟩
  by_cases hyz : y = z
  · subst z
    exact Or.inr ⟨x, y, hx, hy, e⟩
  left
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · rcases Nat.lt_or_gt_of_ne hyz with k | k
    · exact ⟨x, y, z, hx, h, k, e⟩
    rcases Nat.lt_or_gt_of_ne hxz with l | l
    · exact ⟨x, z, y, hx, l, k, e.exchange23⟩
    · exact ⟨z, x, y, hz, l, h, e.exchange23.exchange12⟩
  · rcases Nat.lt_or_gt_of_ne hxz with k | k
    · exact ⟨y, x, z, hy, h, k, e.exchange12⟩
    rcases Nat.lt_or_gt_of_ne hyz with l | l
    · exact ⟨y, z, x, hy, l, k, e.exchange12.exchange23⟩
    · exact ⟨z, y, x, hz, l, h, e.exchange12.exchange23.exchange12⟩

/-- For every input n > 2, a solution implies one with strictly ordered denominators. -/
theorem strict_of_sol {n : ℕ} (hn : 2 < n) (hs : Sol n) : Strict n := by
  rcases strict_or_repeated hs with h | h
  · exact h
  · exact strict_of_twoTerms hn ((repeated_iff_twoTerms (by omega)).mp h)

theorem sol_iff_strict {n : ℕ} (hn : 2 < n) : Sol n ↔ Strict n := by
  refine ⟨strict_of_sol hn, ?_⟩
  rintro ⟨x, y, z, hx, hxy, hyz, e⟩
  exact ⟨x, y, z, hx, hx.trans hxy, (hx.trans hxy).trans hyz, e⟩

/-- The strict inequality is sharp. In a strictly ordered triple the second
denominator is at least two and the third exceeds two. -/
theorem strict_iff_sol_and_gt_two {n : ℕ} : Strict n ↔ Sol n ∧ 2 < n := by
  constructor
  · intro hs
    have hn : 2 < n := by
      obtain ⟨x, y, z, hx, hxy, hyz, e⟩ := hs
      by_contra h
      have h₁ : 2 * (x * y) < x * y * z := by
        rw [mul_comm 2]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hx (hx.trans hxy))
      have h₂ : 2 * (x * z) ≤ x * y * z := by
        rw [mul_comm 2, mul_right_comm x y]
        exact Nat.mul_le_mul_left _ (by omega)
      have h₃ : y * z ≤ x * y * z := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hx
      unfold Eqn at e
      have hu := Nat.mul_le_mul_right (x * y + x * z + y * z) (le_of_not_gt h)
      linarith only [h₁, h₂, h₃, e, hu]
    exact ⟨(sol_iff_strict hn).mpr hs, hn⟩
  · rintro ⟨hs, hn⟩
    exact strict_of_sol hn hs

private theorem prime_three_of_three {m : ℕ} (hm : m % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, dvd_mul_right p k, hp3⟩
    have hp1 : p % 4 = 1 := by
      rcases hp.eq_two_or_odd with he | ho
      · rw [he] at hm
        omega
      · omega
    have hk : k % 4 = 3 := by
      rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hm
      exact hm
    have hklt : k < p * k := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < k by omega)
    obtain ⟨q, hq, hqk, hq3⟩ := ih k hklt hk
    exact ⟨q, hq, hqk.trans (dvd_mul_left k p), hq3⟩

/-- Exact two-term criterion. A nontrivial case of necessity occurs for n ≡ 1 mod 4.
Then 4a − n is a divisor of n² congruent to 3 mod 4. -/
theorem twoTerms_iff_factor {n : ℕ} (hn : 0 < n) :
    TwoTerms n ↔ 2 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  constructor
  · rintro ⟨a, b, _, hb, e⟩
    by_cases he : 2 ∣ n
    · exact Or.inl he
    right
    by_cases h3 : n % 4 = 3
    · exact prime_three_of_three h3
    have hle : n ≤ 4 * a :=
      Nat.le_of_mul_le_mul_right (by rw [e, mul_add]; omega) hb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hdb : d * b = n * a := by
      rw [hd, add_mul, mul_add] at e
      omega
    have hd2 : d ∣ n * n := by
      apply (Nat.dvd_add_iff_left (dvd_mul_left d n)).mpr
      refine ⟨4 * b, ?_⟩
      calc
        n * n + n * d = n * (4 * a) := by rw [hd, mul_add]
        _ = 4 * (d * b) := by rw [hdb]; ring
        _ = d * (4 * b) := by ring
    obtain ⟨p, hp, hpd, hp3⟩ := prime_three_of_three (show d % 4 = 3 by omega)
    exact ⟨p, hp, (hp.dvd_mul.mp (hpd.trans hd2)).elim id id, hp3⟩
  · rintro (⟨k, rfl⟩ | ⟨p, hp, ⟨k, rfl⟩, hp3⟩)
    · exact ⟨k, k, by omega, by omega, by ring⟩
    · let a := p / 4 + 1
      have ha : 4 * a = p + 1 := by unfold a; omega
      have hak := Nat.mul_pos (show 0 < a by omega) (Nat.pos_of_mul_pos_left hn)
      refine ⟨a * k, p * (a * k), hak, Nat.mul_pos hp.pos hak, ?_⟩
      calc
        4 * (a * k) * (p * (a * k)) = (p * k) * (a * k) * (4 * a) := by ring
        _ = p * k * (a * k + p * (a * k)) := by rw [ha]; ring

/-- Precisely the inputs which admit a solution with two equal denominators. -/
theorem repeated_iff_factor {n : ℕ} (hn : 0 < n) :
    Repeated n ↔ 2 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 :=
  (repeated_iff_twoTerms hn).trans (twoTerms_iff_factor hn)

/-- In particular, every solution on a prime p ≡ 1 mod 4 already has distinct terms. -/
theorem no_repeated_prime_one_mod_four {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) :
    ¬ Repeated p := by
  intro hr
  rcases (repeated_iff_factor hp.pos).mp hr with h2 | ⟨q, hq, hqp, hq3⟩
  · omega
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega

end ESC
