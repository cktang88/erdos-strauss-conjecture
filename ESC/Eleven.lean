module

public import ESC.Mordell

@[expose] public section

/-! An exact factorization in the non-square cases of the third offset. -/

namespace ESC

/-- A prime occurring outside the subgroup of squares modulo 11. -/
def Exceptional11 (q : ℕ) : Prop := q.Prime ∧ q % 11 ∈ [2,6]

private theorem bad_prime {b : ℕ} {L : List ℕ} (one : 1 ∈ L)
    (mul : ∀ i ∈ L, ∀ j ∈ L, i*j%11 ∈ L) (hb : 0 < b) (bad : ¬ Fits11 b L) :
    ∃ q, q.Prime ∧ q ∣ b ∧ q%11 ∉ L := by
  unfold Fits11 at bad
  push Not at bad
  let q := Nat.find bad
  obtain ⟨hqb,hq⟩ := Nat.find_spec bad
  have hpos : 0 < q := Nat.pos_of_dvd_of_pos hqb hb
  have hq1 : q ≠ 1 := fun h => hq (by change q%11 ∈ L; rw [h]; exact one)
  refine ⟨q,Nat.prime_def_lt.mpr ⟨by omega,?_⟩,hqb,hq⟩
  intro i hi hid
  by_contra hi1
  obtain ⟨j,hj⟩ := hid
  have hjp : 0 < j := Nat.pos_of_mul_pos_left (show 0 < i*j by rwa [← hj])
  have hip : 0 < i := Nat.pos_of_dvd_of_pos ⟨j,hj⟩ hpos
  have hjlt : j < q := by rw [hj]; exact (lt_mul_of_one_lt_left hjp (by omega))
  have good (k : ℕ) (hk : k < q) (hkd : k ∣ q) : k%11 ∈ L := by
    by_contra hn
    exact Nat.find_min bad hk ⟨dvd_trans hkd hqb,hn⟩
  apply hq
  change q%11 ∈ L
  have h := mul _ (good i hi ⟨j,hj⟩) _ (good j hjlt ⟨i,by rw [hj,mul_comm]⟩)
  rwa [hj, Nat.mul_mod]

private theorem exceptional_of_fit {q b : ℕ} (hf : Confined11 (q*b)) (hq : Exceptional11 q) :
    Fits11 b [1,2] ∨ Fits11 b [1,6] := by
  have lift (L : List ℕ) (h : Fits11 (q*b) L)
      (test : ∀ i ∈ [2,6], i ∈ L →
        (∀ j ∈ L, i*j%11 ∈ L → j ∈ [1,2]) ∨
        (∀ j ∈ L, i*j%11 ∈ L → j ∈ [1,6])) :
      Fits11 b [1,2] ∨ Fits11 b [1,6] := by
    have h₁ (j : ℕ) (hj : j ∣ b) := h j (dvd_mul_of_dvd_right hj q)
    have h₂ (j : ℕ) (hj : j ∣ b) : (q%11)*(j%11)%11 ∈ L := by
      rw [← Nat.mul_mod]
      exact h _ (Nat.mul_dvd_mul_left q hj)
    rcases test _ hq.2 (h _ (Nat.dvd_mul_right q b)) with t | t
    · exact .inl fun j hj => t _ (h₁ j hj) (h₂ j hj)
    · exact .inr fun j hj => t _ (h₁ j hj) (h₂ j hj)
  rcases hf with h | h | h | h <;> exact lift _ h (by simp +decide)

private theorem last_factor {r c : ℕ} (hf : Fits11 (r*c) [1,2] ∨ Fits11 (r*c) [1,6])
    (hr : r%11 ∉ [1]) : r%11 ∈ [2,6] ∧ Fits11 c [1] := by
  have lift (L : List ℕ) (h : Fits11 (r*c) L)
      (test : ∀ i ∈ L, i ∉ [1] → i ∈ [2,6] ∧ ∀ j ∈ L, i*j%11 ∈ L → j ∈ [1]) :
      r%11 ∈ [2,6] ∧ Fits11 c [1] := by
    obtain ⟨hi,t⟩ := test _ (h _ (Nat.dvd_mul_right r c)) hr
    refine ⟨hi,fun j hj => t _ (h j (dvd_mul_of_dvd_right hj r)) ?_⟩
    rw [← Nat.mul_mod]
    exact h _ (Nat.mul_dvd_mul_left r hj)
  rcases hf with h | h <;> exact lift _ h (by simp +decide)

private theorem two_primes {b : ℕ} (hb : 0 < b) (hs : b%11 ∈ [1,3,4,5,9])
    (hf : Confined11 b) (hn : ¬ Fits11 b [1,3,4,5,9]) :
    ∃ q r c, b = q*(r*c) ∧ Exceptional11 q ∧ Exceptional11 r ∧ Fits11 c [1] := by
  obtain ⟨q,hp,⟨t,rfl⟩,hq⟩ := bad_prime (by decide) (by simp +decide) hb hn
  have hq' : Exceptional11 q := by
    refine ⟨hp,?_⟩
    rcases hf with h | h | h | h <;>
      have := h _ (Nat.dvd_mul_right q t) <;> simp at this hq ⊢ <;> omega
  have ht : ¬ Fits11 t [1] := by
    intro h
    have := h _ (dvd_refl t)
    simp only [List.mem_singleton] at this
    rw [Nat.mul_mod, this, mul_one, Nat.mod_mod] at hs
    exact hq hs
  obtain ⟨r,hr,⟨c,rfl⟩,hr'⟩ := bad_prime (by decide) (by simp +decide)
    (Nat.pos_of_mul_pos_left hb) ht
  obtain ⟨h₁,h₂⟩ := last_factor (exceptional_of_fit hf hq') hr'
  exact ⟨q,r,c,rfl,hq',⟨hr,h₁⟩,h₂⟩

private theorem fit_of_primes {q r c : ℕ} (hq : Exceptional11 q)
    (hr : Exceptional11 r) (hc : Fits11 c [1]) : Confined11 (q*(r*c)) := by
  have lift (L : List ℕ) (hL : 1 ∈ L) (ha : q%11 ∈ L) (hb : r%11 ∈ L)
      (hab : q%11*(r%11)%11 ∈ L) : Fits11 (q*(r*c)) L := by
    intro k hk
    obtain ⟨i,t,hi,ht,rfl⟩ := Nat.dvd_mul.mp hk
    obtain ⟨j,w,hj,hw,rfl⟩ := Nat.dvd_mul.mp ht
    have h := List.mem_singleton.mp (hc w hw)
    rw [← mul_assoc, Nat.mul_mod, h, mul_one, Nat.mod_mod]
    rcases (Nat.dvd_prime hq.1).mp hi with rfl | rfl <;>
      rcases (Nat.dvd_prime hr.1).mp hj with rfl | rfl
    · exact hL
    · rwa [one_mul]
    · rwa [mul_one]
    · rwa [Nat.mul_mod]
  have h1 := hq.2
  have h2 := hr.2
  simp at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact .inr (.inl (lift _ (by decide) (by simp [h1]) (by simp [h2]) (by simp [h1,h2])))
  · exact .inr (.inr (.inr (lift _ (by decide) (by simp [h1]) (by simp [h2]) (by simp [h1,h2]))))
  · exact .inr (.inr (.inr (lift _ (by decide) (by simp [h1]) (by simp [h2]) (by simp [h1,h2]))))
  · exact .inr (.inr (.inl (lift _ (by decide) (by simp [h1]) (by simp [h2]) (by simp [h1,h2]))))

/-- Either all divisors are squares modulo 11 or exactly two prime factors,
counted with multiplicity, are exceptional. The rest are 1 modulo 11. -/
theorem no_eleven_iff_factors {n : ℕ} (hn : 0 < n) (h12 : n%12 = 1) :
    ¬ AtOffset n 11 ↔
      let b := n*((n+11)/12)
      Fits11 b [1,3,4,5,9] ∨
        ∃ q r c, b = q*(r*c) ∧ Exceptional11 q ∧ Exceptional11 r ∧ Fits11 c [1] := by
  rw [no_offset_eleven_iff hn h12]
  let t := (n+11)/12
  constructor
  · intro h
    by_cases hf : Fits11 (n*t) [1,3,4,5,9]
    · exact .inl hf
    have ht : t%11 = n%11 := by unfold t; omega
    have hn' : n%11 ≠ 0 := by
      have hh : Confined11 (n*t) := h
      rcases hh with hh|hh|hh|hh <;> have := hh _ (Nat.dvd_mul_right n t) <;> simp at this <;> omega
    have hs : n*t%11 ∈ [1,3,4,5,9] := by
      rw [Nat.mul_mod,ht]
      have tab : ∀ i : Fin 11, i.val ≠ 0 → i.val*i.val%11 ∈ [1,3,4,5,9] := by decide
      exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ hn'
    exact .inr (two_primes (Nat.mul_pos hn (by omega)) hs h hf)
  · rintro (h|⟨q,r,c,he,hq,hr,hc⟩)
    · exact .inl h
    · rw [he]
      exact fit_of_primes hq hr hc

end ESC
