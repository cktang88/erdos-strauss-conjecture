module

public import ESC.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ESC

/-- Usual form, permitting equal denominators. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- The statement with strict inequalities from Formal Conjectures, problem 242. -/
def Problem242 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem eqn_iff_rat {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Eqn n x y z ↔ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  have h : Eqn n x y z ↔ (4 : ℚ)*x*y*z = n*((x:ℚ)*y+x*z+y*z) := by
    unfold Eqn
    norm_cast
  rw [h]
  field_simp
  constructor <;> intro he <;> linarith only [he]

theorem conjecture_iff_nat : Conjecture ↔ ∀ n, 2 ≤ n → Sol n := by
  constructor
  · intro h n hn
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h n hn
    exact ⟨x,y,z,hx,hy,hz,(eqn_iff_rat (by omega) hx hy hz).mpr he⟩
  · intro h n hn
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h n hn
    exact ⟨x,y,z,hx,hy,hz,(eqn_iff_rat (by omega) hx hy hz).mp he⟩

theorem problem242_iff_nat : Problem242 ↔ ∀ n, 2 < n → Strict n := by
  constructor
  · intro h n hn
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h n hn
    exact ⟨x,y,z,hx,hy,hz,(eqn_iff_rat (by omega) hx (by omega) (by omega)).mpr he⟩
  · intro h n hn
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h n hn
    exact ⟨x,y,z,hx,hy,hz,(eqn_iff_rat (by omega) hx (by omega) (by omega)).mp he⟩

theorem sol_two : Sol 2 := ⟨1,2,2,by decide,by decide,by decide,by unfold Eqn; decide⟩

theorem Sol.scale {n k : ℕ} (h : Sol n) (hk : 0 < k) : Sol (n*k) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨x*k,y*k,z*k,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn at *
  calc
    _ = 4*x*y*z*k^3 := by ring
    _ = _ := by rw [he]; ring

theorem sol_of_dvd {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) (hs : Sol m) : Sol n := by
  obtain ⟨k,rfl⟩ := hd
  exact hs.scale (Nat.pos_of_mul_pos_left hn)

theorem conjecture_iff_primes : Conjecture ↔ ∀ p : ℕ, p.Prime → Sol p := by
  rw [conjecture_iff_nat]
  constructor
  · exact fun h p hp => h p hp.two_le
  · intro h n hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact sol_of_dvd (by omega) hd (h p hp)

end ESC
