module

public import ESC.NormEleven
public import ESC.ExceptionLists

@[expose] public section

/-! Apply the full exception table at d=11 to the residual prime.
Losing the prescribed test does not imply losing other multipliers. -/

namespace ESC.ElevenBranch

open scoped NumberTheorySymbols
open Leaves NormEleven ExceptionLists
variable {p b : ℕ}

def Miss (p : ℕ) : Prop := Exceptional (44-p%44) (normalize (factors p))

theorem miss_iff (h : Core p) (hn : J(11 | p) = -1) :
    Miss p ↔ ¬ ∃ s, s ∣ p^2+44 ∧ 44 ∣ s+p := by
  obtain ⟨ht,hp,hg,he⟩ := data h hn
  unfold Miss
  rw [← ExceptionLists.exact ht hp hg he, product h.mordell]
  have := target h hn
  exact not_congr (exists_congr fun s => and_congr_right fun _ => by omega)

theorem fixed (h : Core p) (hn : J(11 | p) = -1)
    (hb : b ∣ (p+11)/12) : b%11 = 1 ∨ b%11 = p%11 := by
  obtain ⟨c,hc⟩ := hb
  have hf := h.survives.1.2
  have hm := h.mordell
  simp [Mordell] at hm
  have hbc : b*c%11=p%11 := by omega
  rw [Nat.mul_mod] at hbc
  rw [hc] at hf
  have hp := target h hn
  have ht : ∀ L ∈ [[1,3,4,5,9],[1,2,4],[1,3,6],[1,2,6]],
      ∀ z ∈ [2,6], z ∈ L → ∀ u ∈ L, ∀ v ∈ L, u*v%11=z → u=1 ∨ u=z := by
    decide
  have aux (L : List ℕ) (hL : L ∈ [[1,3,4,5,9],[1,2,4],[1,3,6],[1,2,6]])
      (hg : Fits11 (p*(b*c)) L) : b%11=1 ∨ b%11=p%11 :=
    ht L hL (p%11) (by simp;omega) (hg _ (Nat.dvd_mul_right ..)) _
      (hg b (dvd_mul_of_dvd_right (Nat.dvd_mul_right ..) p)) _
      (hg c (dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) p)) hbc
  rcases hf with hf|hf|hf|hf <;> exact aux _ (by simp) hf

theorem narrow (h : Core p) (hn : J(11 | p) = -1) :
    p%5 = 1 ∧ p%9 ≠ 7 ∧ p%19 ≠ 8 := by
  have hm := h.mordell
  simp [Mordell] at hm
  have := target h hn
  have h3 := fixed (b:=3) h hn
  have h5 := fixed (b:=5) h hn
  have h19 := fixed (b:=19) h hn
  omega

theorem match_of_not_miss (h : Core p) (hn : J(11 | p) = -1) (he : ¬ Miss p) :
    NormDivisor.Match p := by
  rw [miss_iff h hn,not_not] at he
  obtain ⟨s,hs,hm⟩ := he
  have hp := h.prime.two_le
  have hc := h.mordell
  simp [Mordell] at hc
  exact ⟨11,1,s,le_rfl,hn,by decide,by omega,by simpa using hs,hm⟩

def Need (i : ℕ) : Prop :=
  ∀ p, Core p → ¬ First p → p%5=i → (i=1 → ¬ SmallRoot.Pattern p) →
    (J(11 | p) = -1 → i=1 ∧ Miss p) → NormDivisor.Match p

theorem conjecture_iff : Conjecture ↔ Need 1 ∧ Need 4 := by
  rw [NormDivisor.conjecture_iff]
  constructor
  · intro h
    exact ⟨fun p hc hf _ _ _ => h p hc hf,fun p hc hf _ _ _ => h p hc hf⟩
  rintro ⟨h1,h4⟩ p hc hf
  by_cases hm : J(11 | p) = -1 ∧ ¬ Miss p
  · exact match_of_not_miss hc hm.1 hm.2
  by_cases hp : SmallRoot.Pattern p
  · exact NormDivisor.of_hit ((SmallRoot.iff_pattern hc hf).mpr hp)
  have he : J(11 | p) = -1 → p%5=1 ∧ Miss p :=
    fun hn => ⟨(narrow hc hn).1, by by_contra hx;exact hm ⟨hn,hx⟩⟩
  have h5 : p%5=1 ∨ p%5=4 := by have := hc.mordell;simp [Mordell] at this;omega
  rcases h5 with h|h
  · exact h1 p hc hf h (fun _ => hp) (fun hn => ⟨rfl,(he hn).2⟩)
  · exact h4 p hc hf h (fun _ => hp) (by rwa [← h])

end ESC.ElevenBranch
