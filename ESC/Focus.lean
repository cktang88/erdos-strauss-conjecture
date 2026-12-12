module

public import ESC.Linear
public import ESC.Fifteen
public import ESC.Rotation
public import ESC.TwoShift

@[expose] public section

/-! A single pointwise target connecting the two short searches, the
fourth offset, growth under multiplication and the linear exchange. -/

namespace ESC

/-- Cardinality conditions at all candidate first denominators. -/
def Sparse (p : ℕ) : Prop :=
  ∀ t x : ℕ, 0 < t → t < p → p+t = 4*x → t.Coprime (p*x) →
    2*(divisorSupport t (p*x)).card ≤ t.totient ∧
    ∀ k : ℕ, (p : ZMod t)^(k+1) = -1 →
      (k+1)*(divisorSupport t x).card ≤ k*(divisorSupport t (p*x)).card

theorem sparse_of_not_sol {p : ℕ} (hp : 0 < p) (h : ¬ Sol p) : Sparse p := by
  intro t x ht _ hx hc
  have hf : ¬ AtOffset p t := fun ho => h ho.sol
  exact ⟨support_bound_of_no_offset hp ht hx hc hf,
    fun _ hk => rotation_growth hp hx hc hf hk⟩

/-- No change of problem when using the third Type II search. -/
theorem quick_iff_threeRows {p m n W : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : 0 < n) (hcut : (p/4+m+n)*(W+1) + n^2 < 4*n*m*(W+1)) :
    QuickII (p/4) ↔ TwoShift.ThreeRows (p/4) m n W := by
  have hm := hr.1.1
  simp [Mordell] at hm
  have he : 4*(p/4)+1 = p := by omega
  have h' : (4*(p/4)+1).Prime := by rwa [he]
  exact (Transfer.residual_shortII_iff h' (by omega)).symm.trans
    (TwoShift.shortII_iff_threeRows h' hn hcut)

/-- The remaining witness. v is determined by u,a,s and need not be searched. -/
def Isolated (p : ℕ) : Prop :=
  ∃ u a s v : ℕ, 0 < u ∧ 0 < a ∧ u.Coprime a ∧
    19 ≤ s ∧ s < p ∧ s*v = a*p+u ∧ 4*u*a ∣ s+p ∧ ¬ u*a ∣ p/4 ∧
    ∀ t z, t ∣ s → z ∣ v → ¬ t ≡ p*z [MOD 4*u*a]

private theorem linear_offset {p u a s v : ℕ} (hp : 0 < p)
    (hu : 0 < u) (ha : 0 < a) (hv : s*v = a*p+u) (hd : 4*u*a ∣ s+p) :
    AtOffset p s := by
  obtain ⟨d,hd⟩ := hd
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
  have hv' : 0 < v := Nat.pos_of_mul_pos_left (show 0 < s*v by omega)
  have h : 4*u*a*d*v = a*p+u+p*v := by rw [← hd, add_mul, hv]
  refine ⟨d*a*u,d*u*v,p*d*a*v,by linarith,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  calc
    _ = (4*u*a*d*v)*(p*d^2*u*v*a) := by ring
    _ = (a*p+u+p*v)*(p*d^2*u*v*a) := by rw [h]
    _ = _ := by ring

theorem isolated_iff {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hn : ¬ QuickII (p/4)) : SquarefreeHit p ↔ Isolated p := by
  rw [Linear.reduced_iff hp hr hn]
  constructor
  · rintro ⟨u,a,s,v,hu,ha,hc,hs,hl,hv,hd,hb,h⟩
    refine ⟨u,a,s,v,hu,ha,hc,?_,hl,hv,hd,hb,h⟩
    have h4 := hr.mod_eight
    have hdiv : 4 ∣ s+p := dvd_trans (show 4 ∣ 4*u*a from ⟨u*a,by ring⟩) hd
    have hf := fourthResidual_of_not_quickII hp hr hn
    by_contra! hlt
    exact (fourthResidual_iff_no_small_offset hp.pos).mp hf s (by omega) (by omega)
      (linear_offset hp.pos hu ha hv hd)
  · rintro ⟨u,a,s,v,hu,ha,hc,hs,hl,hv,hd,h⟩
    exact ⟨u,a,s,v,hu,ha,hc,by omega,hl,hv,hd,h⟩

/-- Existence remains open. All earlier filters are necessary for a counterexample. -/
def Focus : Prop :=
  ∀ p : ℕ, p.Prime → FourthResidual p → ¬ QuickII (p/4) → Sparse p → Isolated p

theorem conjecture_iff_focus : Conjecture ↔ Focus := by
  constructor
  · intro h p hp hr hn _
    exact (isolated_iff hp hr.1 hn).mp ((conjecture_iff_missing.mp h) p hp hr.1 hn)
  · intro h
    apply conjecture_iff_residual.mpr
    intro p hp hr
    by_contra hs
    have hm := hr.1.1
    simp [Mordell] at hm
    have he : 4*(p/4)+1 = p := by omega
    have hq : ¬ QuickII (p/4) := by
      intro hq
      have hsol := (quick_or_tight (show (4*(p/4)+1).Prime by rwa [he])
        (by omega)).mpr (.inl hq)
      exact hs (he ▸ hsol)
    have hi := h p hp (fourthResidual_of_not_quickII hp hr hq) hq (sparse_of_not_sol hp.pos hs)
    exact hs (((isolated_iff hp hr hq).mpr hi).sol hp)

end ESC
