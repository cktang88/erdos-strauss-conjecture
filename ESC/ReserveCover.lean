module

public import ESC.ReservePrime

@[expose] public section

/-! Try both allocations of two prime factors, both linear branches,
and both orientations of the leftover divisor. -/
namespace ESC.ReserveCover

variable {p k u A x d l r z M : ℕ}

/-- The second congruence tests the complementary divisor without
inverting a variable residue in the statement. -/
def Test (M A l z x : ℕ) : Prop := M ∣ l*x+z ∨ M ∣ l*A+z*x

instance (M A l z x : ℕ) : Decidable (Test M A l z x) := by unfold Test;infer_instance

def Covered (p M A l r x : ℕ) : Prop :=
  Test M A l p x ∨ Test M A r p x ∨ Test M A l 1 x ∨ Test M A r 1 x

instance (p M A l r x : ℕ) : Decidable (Covered p M A l r x) := by
  unfold Covered;infer_instance

theorem select (hc : M.Coprime A) (hd : d ∣ A) (he : d ≡ x [MOD M])
    (ht : Test M A l z x) : ∃ y, y ∣ l*A ∧ M ∣ y+z := by
  rcases ht with h|h
  · exact ⟨l*d,Nat.mul_dvd_mul_left _ hd,
      (((he.mul_left l).add_right z).dvd_iff dvd_rfl).mpr h⟩
  have ho := hc.of_dvd_right hd
  obtain ⟨b,hb⟩ := hd
  refine ⟨l*b,Nat.mul_dvd_mul_left _ ⟨d,by rw [hb,mul_comm]⟩,?_⟩
  apply ho.dvd_of_dvd_mul_left
  rw [show d*(l*b+z)=l*A+z*d by rw [hb];ring]
  exact (((he.mul_left z).add_left (l*A)).dvd_iff dvd_rfl).mpr h

private theorem trigger (hp : 0 < p) (hu : 0 < u) (hk : 0 < k)
    (hc : (4*u*k).Coprime A) (hl : l*A ∣ k*p+u)
    (hd : d ∣ A) (he : d ≡ x [MOD 4*u*k]) (hz : z ∣ p)
    (ht : Test (4*u*k) A l z x) : Sol p := by
  obtain ⟨y,hy,hc'⟩ := select hc hd he ht
  exact sol_of_sieve_divisor hp hu hk hz (hy.trans hl) hc'

/-- H can be any verified ambient set. D need only give a lower
bound on the support. B records distinct forbidden residues on a miss. -/
theorem force {H D B : Finset ℕ} (hp : 0 < p) (hu : 0 < u) (hk : 0 < k)
    (hc : (4*u*k).Coprime A) (hl : l*A ∣ k*p+u) (hr : r*A ∣ k*p+u)
    (hd : ∀ x ∈ D, ∃ d : ℕ, d ∣ A ∧ d ≡ x [MOD 4*u*k])
    (hb : ∀ x ∈ B, Covered p (4*u*k) A l r x)
    (hD : D ⊆ H) (hB : B ⊆ H) (size : H.card < D.card+B.card) : Sol p := by
  by_contra h
  have hn : Disjoint D B := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨d,h₁,h₂⟩ := hd x hx
    rcases hb x hx' with ht|ht|ht|ht
    · exact h (trigger hp hu hk hc hl h₁ h₂ (dvd_refl _) ht)
    · exact h (trigger hp hu hk hc hr h₁ h₂ (dvd_refl _) ht)
    · exact h (trigger hp hu hk hc hl h₁ h₂ (one_dvd _) ht)
    · exact h (trigger hp hu hk hc hr h₁ h₂ (one_dvd _) ht)
  have hh := Finset.card_le_card (Finset.union_subset hD hB)
  rw [Finset.card_union_of_disjoint hn] at hh
  omega

/-- Six divisor classes and eight tests in an ambient set of size twelve. -/
theorem example9601 : Sol 9601 := by
  let H : Finset ℕ := {1,3,5,9,13,15,19,23,25,27,39,45}
  let D : Finset ℕ := {1,3,5,9,15,45}
  let B : Finset ℕ := {25,27,13,39,9,3,5,15}
  apply force (H:=H) (D:=D) (B:=B) (u:=1) (k:=14) (l:=29) (r:=103) (A:=45)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro x hx
    have h : ∀ x ∈ D, x ∣ 45 := by decide +kernel
    exact ⟨x,h x hx,.refl _⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end ESC.ReserveCover
