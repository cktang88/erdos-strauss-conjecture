module

public import ESC.Character
public import ESC.Mordell
public import ESC.Search
public import ESC.TypeII

@[expose] public section

/-!
# Top-down reduction

The three universal propositions below are open. The theorems prove
equivalences, including an exact characterization of disproof. None of
the open propositions is introduced as an axiom.
-/

namespace ESC

open scoped NumberTheorySymbols

/-- A pointwise target. Only p, not its square, is the input here. -/
def Hit (p : ℕ) : Prop :=
  ∃ x q c : ℕ, p + 15 ≤ 4*x ∧ 2*x < p ∧
    q.Prime ∧ Odd q ∧ q ∣ x ∧ J(q | p) = -1 ∧
    c ∣ x*x ∧ ((4*x-p) ∣ c+x ∨ (4*x-p) ∣ 4*c+1)

/-- The remaining existence problem in terms of denominators and divisors. -/
def Coverage : Prop := ∀ p : ℕ, p.Prime → ThirdResidual p → Hit p

/-- An alternative target where only linear forms have to be factored. -/
def SieveCoverage : Prop := ∀ p : ℕ, p.Prime → ThirdResidual p → ShortSieve p

/-- Another equivalent target using the two families of square divisors. -/
def DualCoverage : Prop := ∀ p : ℕ, p.Prime → ThirdResidual p → DualSweep p

theorem ThirdResidual.mod_eight {p : ℕ} (hr : ThirdResidual p) : p % 8 = 1 := by
  have h := hr.1.1
  simp [Mordell] at h
  omega

theorem residual_iff_hit {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p) :
    Sol p ↔ Hit p := by
  have h8 := hr.mod_eight
  have h4 : p % 4 = 1 := by omega
  have h2 : 2 < p := by have := hp.two_le; omega
  rw [sol_iff_branch_short hp h2 h4]
  constructor
  · rintro ⟨x,hlo,hhi,c,hd,hc⟩
    have hx : 0 < x := by omega
    have hlt : x < p := by omega
    have hcomp := (completes_iff_branch hp h2 hlo hlt).mpr ⟨c,hd,hc⟩
    obtain ⟨q,hq,ho,hqx,hj⟩ := nonresidue_factor hp h8 hx hlt hcomp
    refine ⟨x,q,c,?_,hhi,hq,ho,hqx,hj,hd,hc⟩
    by_contra! hsmall
    obtain ⟨y,z,hy,hz,e⟩ := hcomp
    exact (thirdResidual_iff_no_small_offset hp.pos).mp hr (4*x-p) (by omega)
      (by omega) ⟨x,y,z,by omega,hx,hy,hz,e⟩
  · rintro ⟨x,_,c,hlo,hhi,_,_,_,_,hd,hc⟩
    exact ⟨x,by omega,hhi,c,hd,hc⟩

/-- Only arithmetic at primes outside the first three offsets remains. -/
theorem conjecture_iff_residual :
    Conjecture ↔ ∀ p : ℕ, p.Prime → ThirdResidual p → Sol p := by
  rw [conjecture_iff_primes]
  refine ⟨fun h p hp _ => h p hp, ?_⟩
  intro h p hp
  by_contra hs
  exact hs (h p hp (thirdResidual_of_not_sol hp.two_le hs))

theorem conjecture_iff_coverage : Conjecture ↔ Coverage := by
  rw [conjecture_iff_residual]
  exact ⟨fun h p hp hr => (residual_iff_hit hp hr).mp (h p hp hr),
    fun h p hp hr => (residual_iff_hit hp hr).mpr (h p hp hr)⟩

theorem problem242_iff_coverage : Problem242 ↔ Coverage :=
  conjecture_iff_problem242.symm.trans conjecture_iff_coverage

theorem conjecture_iff_sieveCoverage : Conjecture ↔ SieveCoverage := by
  rw [conjecture_iff_residual]
  have h4 : ∀ p, ThirdResidual p → p % 4 = 1 :=
    fun _ hr => by have := hr.mod_eight; omega
  exact ⟨fun h p hp hr => (sol_iff_shortSieve hp (h4 p hr)).mp (h p hp hr),
    fun h p hp hr => (sol_iff_shortSieve hp (h4 p hr)).mpr (h p hp hr)⟩

theorem conjecture_iff_dualCoverage : Conjecture ↔ DualCoverage := by
  rw [conjecture_iff_residual]
  have h4 : ∀ p, ThirdResidual p → p % 4 = 1 :=
    fun _ hr => by have := hr.mod_eight; omega
  exact ⟨fun h p hp hr => (sol_iff_dualSweep hp (h4 p hr)).mp (h p hp hr),
    fun h p hp hr => (sol_iff_dualSweep hp (h4 p hr)).mpr (h p hp hr)⟩

theorem disproof_iff_residual_failure :
    ¬ Conjecture ↔ ∃ p : ℕ, p.Prime ∧ ThirdResidual p ∧ primeSearch p = false := by
  rw [disproof_iff_failed_search]
  constructor
  · rintro ⟨p,hp,h4,hf⟩
    have h2 : 2 < p := by have := hp.two_le; omega
    have hs : ¬ Sol p := fun h => by
      have := (primeSearch_iff hp h2 h4).mpr h
      simp [hf] at this
    exact ⟨p,hp,thirdResidual_of_not_sol hp.two_le hs,hf⟩
  · rintro ⟨p,hp,hr,hf⟩
    exact ⟨p,hp,by have := hr.mod_eight; omega,hf⟩

end ESC
