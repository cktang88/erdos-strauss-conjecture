module

public import ESC.Focus

@[expose] public section

/-! Negative and positive end points of the reduced search. -/

namespace ESC

/-- The reduced linear search with no auxiliary divisor-set conditions. -/
def PairHit (p : ℕ) : Prop :=
  ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ u.Coprime a ∧ 2*u*a < p ∧ ¬ u*a ∣ p/4 ∧
    19 ≤ s ∧ s < p ∧ s ∣ a*p+u ∧ 4*u*a ∣ s+p

theorem Isolated.pairHit {p : ℕ} (hi : Isolated p) : PairHit p := by
  obtain ⟨u,a,s,v,hu,ha,hc,hs,hl,hv,hd,hn,_⟩ := hi
  have := Nat.le_of_dvd (show 0 < s+p by omega) hd
  exact ⟨u,a,s,hu,ha,hc,by linarith,hn,hs,hl,⟨v,hv.symm⟩,hd⟩

theorem PairHit.sol {p : ℕ} (hp : 0 < p) (h : PairHit p) : Sol p := by
  obtain ⟨u,a,s,hu,ha,_,_,_,_,_,hs,hd⟩ := h
  exact sol_of_sieve_divisor hp hu ha (dvd_refl p) hs hd

theorem sol_iff_isolated {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) : Sol p ↔ Isolated p := by
  refine ⟨fun hs => ?_,fun hi => hi.pairHit.sol hp.pos⟩
  have hm := hr.1.1
  simp [Mordell] at hm
  have he : 4*(p/4)+1 = p := by omega
  have ht := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)
  rw [he] at ht
  exact (isolated_iff hp hr hn).mp (((ht.mp hs).resolve_left hn).squarefree hp hr)

theorem sol_iff_pairHit {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) : Sol p ↔ PairHit p :=
  ⟨fun hs => ((sol_iff_isolated hp hr hn).mp hs).pairHit,PairHit.sol hp.pos⟩

/-- All four conditions and *exhaustion* of the bounded pair search
are necessary and sufficient for a disproof. -/
theorem disproof_iff_exhaustion :
    ¬ Conjecture ↔ ∃ p, Nat.Prime p ∧ FourthResidual p ∧ ¬ QuickII (p/4) ∧
      Sparse p ∧ ¬ PairHit p := by
  rw [conjecture_iff_focus]
  unfold Focus
  push Not
  constructor
  · rintro ⟨p,hp,hr,hn,hsp,hi⟩
    exact ⟨p,hp,hr,hn,hsp,fun h => hi ((sol_iff_isolated hp hr.1 hn).mp (h.sol hp.pos))⟩
  · rintro ⟨p,hp,hr,hn,hsp,h⟩
    exact ⟨p,hp,hr,hn,hsp,fun hi => h hi.pairHit⟩

end ESC
