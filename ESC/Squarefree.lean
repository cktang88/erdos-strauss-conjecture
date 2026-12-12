module

public import ESC.Remaining
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Three-variable Type I target

Remove the square part of the common factor. The product a²d is
unchanged. The coefficients in the two divisor tests are now a,d,s only.
-/

namespace ESC

open scoped NumberTheorySymbols

def SquarefreeHit (p : ℕ) : Prop :=
  ∃ d a s : ℕ, 0 < d ∧ Squarefree d ∧ J(d | p) = -1 ∧
    0 < a ∧ 2*a*d < p ∧ 15 ≤ s ∧ s < p ∧
    s ∣ 4*a^2*d + 1 ∧ 4*a*d ∣ s+p

private theorem complete_I {p a d s : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hs : 0 < s) (hlt : s < p) (hf : s ∣ 4*a^2*d+1) (hr : 4*a*d ∣ s+p) :
    AtOffset p s := by
  obtain ⟨u,hu⟩ := hr
  let x := a*d*u
  have he : p+s = 4*x := by unfold x; rw [add_comm,hu]; ring
  have h : Completes p x := by
    apply (completes_iff_branch hp ho (by omega) (by omega)).mpr
    refine ⟨a^2*d,⟨d*u^2, by unfold x; ring⟩,.inr ?_⟩
    rw [show 4*x-p = s by omega, ← mul_assoc]
    exact hf
  obtain ⟨y,z,hy,hz,eq⟩ := h
  exact ⟨x,y,z,he,by omega,hy,hz,eq⟩

theorem SquarefreeHit.sol {p : ℕ} (hp : p.Prime) (h : SquarefreeHit p) : Sol p := by
  obtain ⟨d,a,s,_,_,_,_,_,hs,hl,hf,hr⟩ := h
  exact (complete_I hp (by omega) (by omega) hl hf hr).sol

theorem TightI.squarefree {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (h : TightI p) : SquarefreeHit p := by
  obtain ⟨u,b,s,_,D,e,hu,hb,hs,hD,hlt,_,hd,_,he,_⟩ := h
  obtain ⟨k,d,rfl,hsq⟩ := exists_sq_mul_squarefree D
  have hk : 0 < k := by by_contra! hz; simp [show k = 0 by omega] at hD
  have hd' : 0 < d := Nat.pos_of_mul_pos_left hD
  have h4 : p % 4 = 1 := by have := hr.mod_eight; omega
  let a := b*k
  have ha : 0 < a := Nat.mul_pos hb hk
  have hf : s*e = 4*a^2*d+1 := by unfold a; rw [he]; ring
  have hx : s+p = 4*a*d*(u*k) := by unfold a; rw [hd]; ring
  have hdiv : 4*a*d ∣ s+p := ⟨_,hx⟩
  have hsign := typeI_sign h4 hd' (show 4*d ∣ s+p from
    dvd_trans (show 4*d ∣ 4*a*d from ⟨a,by ring⟩) hdiv) hf
  have hbnd : 2*a*d < p := by
    have hmul := Nat.le_mul_of_pos_right (4*a*d) (Nat.mul_pos hu hk)
    linarith only [hx,hmul,hlt]
  have hf' : s ∣ 4*a^2*d+1 := ⟨e,hf.symm⟩
  refine ⟨d,a,s,hd',hsq,hsign,ha,hbnd,?_,hlt,hf',hdiv⟩
  have ho : 2 < p := by have := hp.two_le; omega
  have hoff := complete_I hp ho hs hlt hf' hdiv
  have h₄ : 4 ∣ s+p := dvd_trans (show 4 ∣ 4*a*d from ⟨a*d,by ring⟩) hdiv
  by_contra! hsmall
  exact (thirdResidual_iff_no_small_offset hp.pos).mp hr s hs (by omega) hoff

theorem SquarefreeHit.tightI {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (h : SquarefreeHit p) : TightI p := by
  obtain ⟨d,a,s,hd,_,_,ha,_,hs,hlt,hf,⟨u,hu⟩⟩ := h
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 4*a*d*u by omega)
  have hsum : s+p = 4*u*a*d := by rw [hu]; ring
  have hbound : 2*u*a < p := by
    have hle := Nat.le_mul_of_pos_right (4*u*a) hd
    linarith only [hsum,hlt,hle]
  have hdiv : s ∣ a*p+u := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left s a)).mpr
    rw [show a*s + (a*p+u) = u*(4*a^2*d+1) by
      rw [← add_assoc, ← mul_add, hsum]
      ring]
    exact dvd_mul_of_dvd_right hf _
  obtain ⟨v,hv⟩ := hdiv
  exact tighten_typeI hp hm hu0 ha (by omega) hlt hbound hv hsum

theorem tightI_iff_squarefreeHit {p : ℕ} (hp : p.Prime) (hr : ThirdResidual p) :
    TightI p ↔ SquarefreeHit p :=
  ⟨TightI.squarefree hp hr, SquarefreeHit.tightI hp (by have := hr.mod_eight; omega)⟩

/-- An explicit missing implication with a squarefree nonresidue as the outer parameter. -/
def Missing : Prop :=
  ∀ p : ℕ, p.Prime → ThirdResidual p → ¬ QuickII (p/4) → SquarefreeHit p

theorem conjecture_iff_missing : Conjecture ↔ Missing := by
  rw [conjecture_iff_remaining]
  exact ⟨fun h p hp hr hn => (tightI_iff_squarefreeHit hp hr).mp (h p hp hr hn),
    fun h p hp hr hn => (tightI_iff_squarefreeHit hp hr).mpr (h p hp hr hn)⟩

end ESC
