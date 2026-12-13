module

public import ESC.ReserveCover

@[expose] public section

/-! For either linear form divisible by 27, one prime in twelve
explicit classes suffices and is necessary for a hit on this form. -/
namespace ESC.Reserve56

open ReserveCover

/-- The negative classes for the symbol (-14/x) on units modulo 56.
The proofs below use only this list of residues. -/
def neg : Finset ℕ := {11,17,29,31,33,37,41,43,47,51,53,55}

def Hit (p k u : ℕ) : Prop :=
  ∃ y, y ∣ k*p+u ∧ (56 ∣ y+1 ∨ 56 ∣ y+p)

variable {p k u r n : ℕ}

set_option maxHeartbeats 1600000 in
private theorem split : ∀ a b : Fin 56,
    (a.val*b.val)%56 ∈ neg → a.val ∈ neg ∨ b.val ∈ neg := by
  decide +kernel

theorem prime_of_neg (h : n%56 ∈ neg) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r%56 ∈ neg := by
  induction n using Nat.recOnMul with
  | zero => exact absurd h (by decide)
  | one => exact absurd h (by decide)
  | prime p hp => exact ⟨p,hp,dvd_refl _,h⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at h
    rcases split ⟨a%56,by omega⟩ ⟨b%56,by omega⟩ h with hx|hx
    · obtain ⟨r,hr,hd,hn⟩ := ha hx
      exact ⟨r,hr,dvd_mul_of_dvd_left hd _,hn⟩
    · obtain ⟨r,hr,hd,hn⟩ := hb hx
      exact ⟨r,hr,dvd_mul_of_dvd_right hd _,hn⟩

private theorem table : ∀ a ∈ ({9,25} : Finset ℕ), ∀ b ∈ ({1,14} : Finset ℕ),
    ((b*a+(15-b))%56).Coprime 56 ∧
    ∀ x ∈ neg, ∃ c ∈ ({1,3,9,27} : Finset ℕ),
      Test 56 (b*a+(15-b)) 1 1 (c*x) ∨ Test 56 (b*a+(15-b)) 1 a (c*x) := by
  decide +kernel

private theorem liftTest {A C z w x : ℕ} (hA : C ≡ A [MOD 56]) (hz : w ≡ z [MOD 56])
    (ht : Test 56 C 1 w x) : Test 56 A 1 z x := by
  rcases ht with h|h
  · exact .inl (((hz.add_left _).dvd_iff dvd_rfl).mp h)
  · exact .inr ((((hA.mul_left 1).add (hz.mul_right x)).dvd_iff dvd_rfl).mp h)

theorem hit_iff (hp : p%56 ∈ ({9,25} : Finset ℕ))
    (hf : k=14 ∧ u=1 ∨ k=1 ∧ u=14) (h27 : 27 ∣ k*p+u) :
    Hit p k u ↔ ∃ r, r.Prime ∧ r ∣ k*p+u ∧ r%56 ∈ neg := by
  constructor
  · rintro ⟨y,hy,hz⟩
    have hn : y%56 ∈ neg := by
      have h : y%56 ∈ ({55,47,31} : Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp ⊢
        omega
      exact (show ({55,47,31} : Finset ℕ) ⊆ neg by decide) h
    obtain ⟨r,hr,hd,h⟩ := prime_of_neg hn
    exact ⟨r,hr,hd.trans hy,h⟩
  rintro ⟨r,hr,hd,h⟩
  have hn : 3 ≠ r := by rintro rfl; exact absurd h (by decide)
  have co : Nat.Coprime 27 r := ((Nat.coprime_primes Nat.prime_three hr).mpr hn).pow_left 3
  have hk : k ∈ ({1,14} : Finset ℕ) := by simp; omega
  obtain ⟨hc,ht⟩ := table _ hp _ hk
  rw [show 15-k=u by omega] at hc ht
  have he := ((Nat.mod_modEq p 56).mul_left k).add_right u
  have hc' : Nat.Coprime 56 (k*p+u) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,← show _ = _ from he]
    exact hc
  obtain ⟨c,hc,ht⟩ := ht _ h
  have hcd : c ∣ 27 := (show ∀ c ∈ ({1,3,9,27} : Finset ℕ), c ∣ 27 by decide) _ hc
  have hy := (Nat.mul_dvd_mul hcd (dvd_refl r)).trans (co.mul_dvd_of_dvd_of_dvd h27 hd)
  have eq := ((Nat.mod_modEq r 56).symm.mul_left c)
  rcases ht with h₁|h₂
  · obtain ⟨y,hy',hv⟩ := select hc' hy eq (liftTest he (.refl 1) h₁)
    exact ⟨y,by simpa using hy',.inl hv⟩
  · obtain ⟨y,hy',hv⟩ := select hc' hy eq (liftTest he (Nat.mod_modEq p 56) h₂)
    exact ⟨y,by simpa using hy',.inr hv⟩

theorem force (hp : p%56 ∈ ({9,25} : Finset ℕ))
    (hf : k=14 ∧ u=1 ∨ k=1 ∧ u=14) (h27 : 27 ∣ k*p+u)
    (hr : r.Prime) (hd : r ∣ k*p+u) (hn : r%56 ∈ neg) : Sol p := by
  obtain ⟨y,hy,hs⟩ := (hit_iff hp hf h27).mpr ⟨r,hr,hd,hn⟩
  have h : 0 < p := by simp at hp; omega
  have he : 4*u*k=56 := by rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [← he] at hs
  rcases hs with hz|hz
  · exact sol_of_sieve_divisor h (by omega) (by omega) (one_dvd _) hy hz
  · exact sol_of_sieve_divisor h (by omega) (by omega) (dvd_refl _) hy hz

end ESC.Reserve56
