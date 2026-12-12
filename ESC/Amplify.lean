module

public import ESC.Remaining
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Scaling Type II witnesses at multiples

If the denominator not prescribed as a multiple of the input is itself
divisible by the scaling factor, division gives a solution at the old input.
The transferable events at a fixed index are duplicates. See research/Strategy.md.
-/

namespace ESC.Amplify

open Finset

variable {i r p m c H : ℕ}

/-- The dual row without the restriction that the input be 1 modulo 4. -/
def Event (n i r : ℕ) : Prop :=
  r ∣ i^2 ∧ (4*i-1) ∣ n+4*r

private theorem coprime_divisor (hi : 0 < i) (hr : r ∣ i^2) :
    (4*i-1).Coprime r := by
  have hc : (4*i-1).Coprime (4*i) := by
    conv_rhs => rw [show 4*i = 4*i-1+1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact ((hc.of_dvd_right (Nat.dvd_mul_left i 4)).pow_right 2).of_dvd_right hr

/-- Realization, including the denominator needed for the scaling test. -/
theorem Event.realize {n : ℕ} (hn : 0 < n) (hi : 0 < i) (h : Event n i r) :
    ∃ x k : ℕ, 0 < x ∧ 0 < k ∧ (4*i-1)*x = n*i+r ∧ x*i = r*k ∧
      Eqn n x (n*i) (n*k) := by
  obtain ⟨hr,hd⟩ := h
  have hq : 4*i-1+1 = 4*i := by omega
  have hd' : 4*i-1 ∣ n*i+r := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (4*i-1) r)).mpr
    rw [show n*i+r+(4*i-1)*r = (n+4*r)*i by
      linarith only [congrArg (· * r) hq]]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨x,hx⟩ := hd'
  have hxp := Nat.pos_of_mul_pos_left (show 0 < (4*i-1)*x by rw [← hx]; positivity)
  have hk : r ∣ x*i := by
    apply (coprime_divisor hi hr).symm.dvd_of_dvd_mul_left
    rw [← mul_assoc,← hx,add_mul,mul_assoc,← sq]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hr n) (Nat.dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hk
  have hkp := Nat.pos_of_mul_pos_left (show 0 < r*k by rw [← hk]; positivity)
  refine ⟨x,k,hxp,hkp,hx.symm,hk,?_⟩
  have hred : 4*x*i*k = n*i*k+x*i+x*k := by
    linarith only [congrArg (· * k) hx,congrArg (· * (x*k)) hq,hk]
  unfold Eqn
  linarith only [congrArg (· * n^2) hred]

/-- For q = 4i-1, qx = mpi+r. The other two denominators contain mp.
The denominator x is divisible by m exactly when the divisor r is. -/
theorem scale_iff (hi : 0 < i) (hr : r ∣ i^2) {x : ℕ}
    (hx : (4*i-1)*x = m*p*i+r) : m ∣ x ↔ m ∣ r := by
  have hmpi : m ∣ m*p*i := dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  constructor
  · intro h
    apply (Nat.dvd_add_iff_right hmpi).mpr
    rw [← hx]
    exact dvd_mul_of_dvd_right h _
  · intro h
    apply ((coprime_divisor hi hr).of_dvd_right h).symm.dvd_of_dvd_mul_left
    rw [hx]
    exact Nat.dvd_add hmpi h

/-- Every directly transferable event is precisely a copy of a base event.
For an existing hit at c, the multiplicity is the number of divisors of i²/c. -/
theorem lift_iff (hi : 0 < i) :
    Event (m*p) i (m*c) ↔ Event p i c ∧ m ∣ i^2/c := by
  unfold Event
  rw [show m*p+4*(m*c) = m*(p+4*c) by ring]
  constructor
  · rintro ⟨h,hd⟩
    have hdiv := dvd_trans (Nat.dvd_mul_left c m) h
    have hm := dvd_trans (Nat.dvd_mul_right m c) h
    exact ⟨⟨hdiv,(coprime_divisor hi hm).dvd_mul_left.mp hd⟩,
      (Nat.dvd_div_iff_mul_dvd hdiv).mpr (by rwa [mul_comm])⟩
  · rintro ⟨⟨h,hd⟩,hm⟩
    exact ⟨by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd h).mp hm,
      dvd_mul_of_dvd_right hd _⟩

/-- A transferable hit anywhere forces the original short two-row search.
The multiplier and the lifted index have no upper bound. -/
theorem quickII_of_scaled {M : ℕ} (hp : (4*M+1).Prime) (hM : M%3 = 0)
    (hi : 0 < i) (h : Event (m*(4*M+1)) i r) (hm : m ∣ r) : QuickII M := by
  obtain ⟨c,rfl⟩ := hm
  have base := ((lift_iff hi).mp h).1
  obtain ⟨j,hj,hb,hf,_⟩ := Transfer.dual_to_fixed (M := M) (r := c) hi base
  exact (Transfer.residual_shortII_iff hp hM).mp
    ((Transfer.fixed_iff_shortII hp).mp ⟨j,c,hj,hb,hf⟩)

/-- Potential multipliers at indices up to H, independent of the input. -/
def candidates (H : ℕ) : Finset ℕ :=
  (range H).biUnion fun j => (range (H/(j+1))).image fun k => (k+1)*(j+1)^2

theorem mem_candidates_iff :
    m ∈ candidates H ↔ ∃ i : ℕ, 0 < i ∧ i ≤ H ∧ m ∣ i^2 := by
  unfold candidates
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact ⟨(k+1)*(j+1),by positivity,
      (Nat.le_div_iff_mul_le (by omega)).mp (mem_range.mp hk),⟨k+1,by ring⟩⟩
  · rintro ⟨i,hi,hb,hm⟩
    have hm' := Nat.pos_of_dvd_of_pos hm (show 0 < i^2 by positivity)
    obtain ⟨g,b,a,hg,hba,hmg,hig⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left i hm')
    have hbg : b ∣ g := by
      have h : b*g ∣ (a*a*g)*g := by
        rw [← hmg,show a*a*g*g = (a*g)^2 by ring,← hig]
        exact hm
      exact (hba.mul_right hba).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg h)
    have hgi : g ≤ i := Nat.le_of_dvd hi ⟨a,by rw [hig,mul_comm]⟩
    have hb' := Nat.pos_of_dvd_of_pos hbg hg
    have hle := Nat.le_of_dvd hg hbg
    obtain ⟨k,hk⟩ := hbg
    have hk' := Nat.pos_of_mul_pos_left (hk ▸ hg : 0 < b*k)
    apply mem_biUnion.mpr
    refine ⟨b-1,mem_range.mpr (by omega),mem_image.mpr ⟨k-1,?_,?_⟩⟩
    · apply mem_range.mpr
      rw [Nat.sub_add_cancel hb']
      have := (Nat.le_div_iff_mul_le hb').mpr
        (show k*b ≤ H by rw [mul_comm,← hk]; omega)
      omega
    · rw [Nat.sub_add_cancel hb',Nat.sub_add_cancel hk',hmg,hk]
      ring

/-- A uniform divisor-sum bound, with no assumptions on p or the sieve. -/
theorem card_candidates (H : ℕ) :
    (candidates H).card ≤ ∑ j ∈ range H, H/(j+1) := by
  unfold candidates
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  exact card_image_le.trans (le_of_eq (card_range _))

/-- For every input, only this many distinct multipliers can give a directly
transferable solution through a dual index at most H. -/
theorem card_scaled {S : Finset ℕ}
    (h : ∀ m ∈ S, ∃ i r x : ℕ, 0 < i ∧ i ≤ H ∧ Event (m*p) i r ∧
      (4*i-1)*x = m*p*i+r ∧ m ∣ x) :
    S.card ≤ ∑ j ∈ range H, H/(j+1) := by
  apply le_trans _ (card_candidates H)
  apply card_le_card
  intro m hm
  obtain ⟨i,r,x,hi,hb,ev,hx,hdiv⟩ := h m hm
  exact mem_candidates_iff.mpr ⟨i,hi,hb,dvd_trans ((scale_iff hi ev.1 hx).mp hdiv) ev.1⟩

/-- Even a partial scaling cannot absorb e/x into 1/(p*i) to form one
unit fraction. This rules out a repair that keeps the other multiple unchanged. -/
theorem no_single_merge (hp : p.Prime) (hi : 0 < i) (hb : i < p)
    (hr : r ∣ i^2) {x e : ℕ} (hx : (4*i-1)*x = m*p*i+r) (he : 0 < e) :
    ¬ ∃ y : ℕ, 0 < y ∧ x*(p*i) = y*(x+e*(p*i)) := by
  have hpx : ¬ p ∣ x := by
    intro h
    have hpr : p ∣ r := by
      apply (Nat.dvd_add_iff_right
        (dvd_mul_of_dvd_left (Nat.dvd_mul_left p m) i)).mpr
      rw [← hx]
      exact dvd_mul_of_dvd_right h _
    exact (not_le.mpr hb) (Nat.le_of_dvd hi (hp.dvd_of_dvd_pow (dvd_trans hpr hr)))
  rintro ⟨y,hy,h⟩
  have hpy : p ∣ y := by
    have hdiv : p ∣ y*(x+e*(p*i)) := by rw [← h]; exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
    refine (hp.dvd_mul.mp hdiv).resolve_right ?_
    exact fun hs => hpx ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (Nat.dvd_mul_right p i) e)).mpr hs)
  obtain ⟨j,hj⟩ := hpy
  have hjp := Nat.pos_of_mul_pos_left (hj ▸ hy : 0 < p*j)
  have hred : x*i = x*j+p*(e*i*j) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linarith only [h,congrArg (· * (x+e*(p*i))) hj]
  have hjlt : j < i := by
    have := hp.pos
    exact Nat.lt_of_mul_lt_mul_left (a := x) (by rw [hred]; exact lt_add_of_pos_right _ (by positivity))
  have hsub : p ∣ x*(i-j) := by
    rw [Nat.mul_sub, hred, Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_right _ _
  have := Nat.le_of_dvd (show 0 < i-j by omega) ((hp.dvd_mul.mp hsub).resolve_left hpx)
  omega

end ESC.Amplify
