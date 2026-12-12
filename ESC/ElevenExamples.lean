module

public import ESC.Eleven
public import ESC.Completion

@[expose] public section

namespace ESC

/-- The first five possible shifts at a prime congruent to 1 modulo 4. -/
def MissesFive (p : ℕ) : Prop :=
  p.Prime ∧ ∀ t : ℕ, 0 < t → t ≤ 19 → ¬ AtOffset p t

private theorem misses_of_tests {p : ℕ} (hp : p.Prime) (hlo : 19 < p) (h4 : p%4 = 1)
    (h : ∀ i : Fin 5, testFirst p (p/4+1+i.val) = false) : MissesFive p := by
  refine ⟨hp,?_⟩
  rintro t ht ht' ⟨x,y,z,he,_,hy,hz,eq⟩
  have hit := (testFirst_iff hp (by omega) h4 (show p < 4*x by omega)
    (by omega)).mpr ⟨y,z,hy,hz,eq⟩
  have hx := h ⟨x-(p/4+1),by omega⟩
  change testFirst p (p/4+1+(x-(p/4+1))) = false at hx
  rw [show p/4+1+(x-(p/4+1)) = x by omega, hit] at hx
  contradiction


/-- Verify factored counterexamples by expanding each prime factor of x
into three choices in x², allowing repetitions in the factor list. -/
def rejects (t x : ℕ) : List ℕ → ℕ → Bool
  | [], a => decide (¬ (t ∣ a+x ∨ t ∣ 4*a+1))
  | q::L, a => rejects t x L a && rejects t x L (a*q) && rejects t x L (a*q*q)

theorem rejects_sound {t x a c : ℕ} {L : List ℕ} (hL : ∀ q ∈ L, Nat.Prime q)
    (hc : c ∣ L.prod * L.prod) (h : rejects t x L a = true) :
    ¬ (t ∣ a*c+x ∨ t ∣ 4*(a*c)+1) := by
  induction L generalizing a c with
  | nil =>
    simp at hc
    subst c
    simpa [rejects] using h
  | cons q L ih =>
    have hq := hL q (by simp)
    have hl : ∀ r ∈ L, Nat.Prime r := fun r hr => hL r (by simp [hr])
    rw [List.prod_cons, mul_mul_mul_comm] at hc
    obtain ⟨b,d,hb,hd,rfl⟩ := Nat.dvd_mul.mp hc
    obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hb
    simp only [rejects, Bool.and_eq_true] at h
    rcases (Nat.dvd_prime hq).mp hi with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hj with rfl|rfl
    · simpa using ih hl hd h.1.1
    · simpa [mul_assoc] using ih hl hd h.1.2
    · simpa [mul_assoc] using ih hl hd h.1.2
    · simpa [mul_assoc] using ih hl hd h.2

private theorem batch {p : ℕ} (rows : List (List ℕ)) (hp : p.Prime) (hlo : 19 < p)
    (h4 : p%4 = 1) (hL : ∀ L ∈ rows, ∀ q ∈ L, Nat.Prime q)
    (hprod : ∀ i : Fin 5, p/4+1+i.val ∈ rows.map List.prod)
    (h : rows.all (fun L => rejects (4*L.prod-p) L.prod L 1) = true) :
    MissesFive p := by
  apply misses_of_tests hp hlo h4
  intro i
  obtain ⟨L,hmem,hx⟩ := List.mem_map.mp (hprod i)
  rw [← hx]
  apply Bool.eq_false_iff.mpr
  intro ht
  have h₀ : p < 4*L.prod := by omega
  have h₁ : L.prod < p := by omega
  have hc := (testFirst_iff hp (by omega) h4 h₀ h₁).mp ht
  obtain ⟨c,hd,hit⟩ := (completes_iff_branch hp (by omega) h₀ h₁).mp hc
  have hn := rejects_sound (hL L hmem) hd (List.all_eq_true.mp h L hmem)
  rw [one_mul] at hn
  exact hn hit

/-- Each exceptional pattern at 11 can coexist with failure at both 15 and 19. -/
theorem exceptional_misses_five :
    MissesFive 1201 ∧ MissesFive 94441 ∧ MissesFive 174241 := by
  refine ⟨batch [[7,43],[2,151],[3,101],[2,2,2,2,19],[5,61]] ?_ ?_ ?_ ?_ ?_ ?_,
    batch [[7,3373],[2,2,5903],[3,17,463],[2,11807],[5,4723]] ?_ ?_ ?_ ?_ ?_ ?_,
    batch [[7,7,7,127],[2,23,947],[3,13,1117],[2,2,10891],[5,8713]] ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals first | (norm_num; done) | decide +kernel

end ESC
