module

public import ESC.SecondPrime
public import ESC.PairBound

@[expose] public section

/-! A finite sieve on the reciprocal progression. No asymptotic input. -/

namespace ESC.Avoid

open Finset
open scoped NumberTheorySymbols

variable {p q m t r i j B L A : ℕ}

/-- An upper bound on the number of positions covered by the listed primes.
It depends on the actual primes, not only their number. -/
def cost (S : Finset ℕ) (B : ℕ) : ℕ := ∑ r ∈ S, ((B-1)/r+1)

private theorem apart (eq : p*t+1 = 4*q*m) (hr : r.Prime)
    (hi : r ∣ m+p*(A+i)) (hj : r ∣ m+p*(A+j)) (hlt : i < j) :
    r ≤ j-i := by
  have hn : ¬ r ∣ p := by
    intro h
    have hd := dvd_mul_of_dvd_right hi (4*q)
    rw [← SecondPrime.row eq (A+i)] at hd
    exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp hd)
  have hd := Nat.dvd_sub hj hi
  rw [Nat.add_sub_add_left, ← Nat.mul_sub, Nat.add_sub_add_left] at hd
  exact Nat.le_of_dvd (by omega) ((hr.dvd_mul.mp hd).resolve_left hn)

private theorem hits (eq : p*t+1 = 4*q*m) (hr : r.Prime) (A B : ℕ) :
    ((range B).filter fun i => r ∣ m+p*(A+i)).card ≤ (B-1)/r+1 := by
  rw [← card_range ((B-1)/r+1)]
  apply card_le_card_of_injOn (fun i => i/r)
  · intro i hi
    have h := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ B-1)))
  · intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change i/r = j/r at he
    rcases lt_trichotomy i j with h|h|h
    · have hgap := apart eq hr hi' hj' h
      have hu := (Nat.div_le_iff_le_mul hr.pos).mp he.ge
      have hl := Nat.div_mul_le_self i r
      omega
    · exact h
    · have hgap := apart eq hr hj' hi' h
      have hu := (Nat.div_le_iff_le_mul hr.pos).mp he.le
      have hl := Nat.div_mul_le_self j r
      omega

/-- Every block has at least B minus the stated cost many cofactors that
avoid *all* primes in S, even if some primes in S have positive character. -/
theorem escape (eq : p*t+1 = 4*q*m) (A B : ℕ) (S : Finset ℕ)
    (hs : ∀ r ∈ S, Nat.Prime r) :
    ∃ I : Finset ℕ, B ≤ I.card + cost S B ∧
      ∀ i ∈ I, i < B ∧ ∀ r ∈ S, ¬ r ∣ m+p*(A+i) := by
  let F (r : ℕ) := (range B).filter fun i => r ∣ m+p*(A+i)
  have hc : (S.biUnion F).card ≤ cost S B :=
    card_biUnion_le.trans (sum_le_sum fun r hr => hits eq (hs r hr) A B)
  refine ⟨range B \ S.biUnion F,?_,?_⟩
  · have h := card_le_card_sdiff_add_card (s:=range B) (t:=S.biUnion F)
    rw [card_range] at h
    exact h.trans (Nat.add_le_add_left hc _)
  · intro i hi
    obtain ⟨hi, hnot⟩ := mem_sdiff.mp hi
    exact ⟨mem_range.mp hi,fun r hr hd =>
      hnot (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hi,hd⟩⟩)⟩

/-- A local analogue of the Jacobsthal application, with a computable
hypothesis on the given N instead of a uniform constant for all moduli. -/
theorem fresh (hp : Odd p) (hq : J(q | p) = -1) (eq : p*t+1 = 4*q*m)
    {N : ℕ} (hn : 0 < N) (hcost : cost N.primeFactors B < B) (A : ℕ) :
    ∃ i : ℕ, i < B ∧ (m+p*(A+i)).Coprime N ∧
      ∃ r, SecondPrime.Factor p m (A+i) r ∧ ¬ r ∣ N := by
  obtain ⟨I, hI, h⟩ := escape eq A B N.primeFactors (fun _ hr => (Nat.mem_primeFactors.mp hr).1)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
  obtain ⟨hib,havoid⟩ := h i hi
  obtain ⟨r, hr⟩ := SecondPrime.supply hp hq eq (A+i)
  refine ⟨i,hib,Nat.coprime_of_dvd' ?_,r,hr,?_⟩
  · intro d hd h₁ h₂
    exact (havoid d (Nat.mem_primeFactors.mpr ⟨hd,h₂,hn.ne'⟩) h₁).elim
  · exact fun hd => havoid r (Nat.mem_primeFactors.mpr ⟨hr.1,hd,hn.ne'⟩) hr.2.1

def band (L B : ℕ) : Finset ℕ := (Ico L B).filter Nat.Prime

/-- Many positions give pairwise distinct primes at least as large as
the full block length, including when the block is longer than L. -/
theorem large (hp : Odd p) (hq : J(q | p) = -1) (eq : p*t+1 = 4*q*m)
    (hL : ∀ r : ℕ, r.Prime → J(r | p) = -1 → L ≤ r) (A B : ℕ) :
    ∃ I : Finset ℕ, ∃ f : ℕ → ℕ, B ≤ I.card + cost (band L B) B ∧
      Set.InjOn f I ∧ ∀ i ∈ I, i < B ∧ B ≤ f i ∧ SecondPrime.Factor p m (A+i) (f i) := by
  obtain ⟨I,hI,hh⟩ := escape eq A B (band L B) (fun _ hr => (mem_filter.mp hr).2)
  choose f hf using fun i : ℕ => SecondPrime.supply hp hq eq (A+i)
  have big (i : ℕ) (hi : i ∈ I) : B ≤ f i := by
    by_contra! hlt
    have hr := hf i
    exact (hh i hi).2 _ (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨hL _ hr.1 hr.2.2,hlt⟩,hr.1⟩) hr.2.1
  refine ⟨I,f,hI,?_,fun i hi => ⟨(hh i hi).1,big i hi,hf i⟩⟩
  intro i hi j hj he
  have h₁ := hf i
  rw [he] at h₁
  have h₂ := hf j
  have hi' := (hh i hi).1
  have hj' := (hh j hj).1
  have hb := big j hj
  rcases lt_trichotomy i j with h|h|h
  · have := apart eq h₂.1 h₁.2.1 h₂.2.1 h
    omega
  · exact h
  · have := apart eq h₂.1 h₂.2.1 h₁.2.1 h
    omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem cost_127 : cost (band 11 127) 127 = 100 := by decide +kernel

theorem mordell (hm : Mordell p) (hq : J(q | p) = -1) (eq : p*t+1 = 4*q*m) (A : ℕ) :
    ∃ I : Finset ℕ, ∃ f : ℕ → ℕ, 27 ≤ I.card ∧
      Set.InjOn f I ∧ ∀ i ∈ I, i < 127 ∧ 127 ≤ f i ∧ SecondPrime.Factor p m (A+i) (f i) := by
  have hp : Odd p := by
    have : p%2 = 1 := by simp [Mordell] at hm; omega
    exact Nat.odd_iff.mpr this
  have hl (r : ℕ) (hr : r.Prime) (hn : J(r | p) = -1) : 11 ≤ r := by
    by_contra! hlt
    have := hm.small_symbol hr.pos hlt
    omega
  obtain ⟨I,f,hI,hf⟩ := large hp hq eq hl A 127
  rw [cost_127] at hI
  exact ⟨I,f,by omega,hf⟩

/-- The positive character cofactor remains below p even after extending
the original block beyond the least nonresidue. -/
theorem initial (hm : Mordell p) (hp : 1 < p) (hq : J(q | p) = -1)
    (eq : p*t+1 = 4*q*m) (ht : t < 4*q) :
    ∃ I : Finset ℕ, ∃ f : ℕ → ℕ, 27 ≤ I.card ∧ Set.InjOn f I ∧
      ∀ i ∈ I, i < 127 ∧ 127 ≤ f i ∧ SecondPrime.Factor p m i (f i) ∧
        ∃ h : ℕ, m+p*i = f i*h ∧ 0 < h ∧ h < p ∧ J(h | p) = 1 := by
  obtain ⟨I,f,hcard,hinj,hf⟩ := mordell hm hq eq 0
  refine ⟨I,f,hcard,hinj,?_⟩
  intro i hi
  obtain ⟨hi',hbig,hr⟩ := hf i hi
  rw [zero_add] at hr
  obtain ⟨h,hh⟩ := hr.2.1
  have hop : Odd p := Nat.odd_iff.mpr (by simp [Mordell] at hm; omega)
  exact ⟨hi',hbig,hr,h,hh,SecondPrime.remainder hop hq eq ht hp hr (by omega) hh⟩

end ESC.Avoid
