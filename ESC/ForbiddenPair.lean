module

public import ESC.Linear
public import ESC.TwoShift

@[expose] public section

/-! A Type I label with a unit coefficient can meet Type II at the
same label even when both original linear divisor tests miss. -/
namespace ESC.ForbiddenPair
open Transfer TwoShift

variable {M d s g : ℕ}

/-- At either unit orientation, the complementary divisor test for d
is available precisely when d divides the square of M. -/
theorem same_label (hm : 4*d ∣ s+(4*M+1)) :
    ∃ h : ℕ, 0<h ∧ 4*h-1=s ∧ (d ∣ h^2 ↔ d ∣ M^2) := by
  obtain ⟨k,hk⟩ := hm
  have hx : 4 ∣ s+1 := by rw [mul_assoc] at hk; omega
  obtain ⟨h,hh⟩ := hx
  have he : d*k=h+M := by rw [mul_assoc] at hk; omega
  have eq : h^2+(h+M)*M=M^2+(h+M)*h := by ring
  have hv : d∣h+M := ⟨k,he.symm⟩
  refine ⟨h,by omega,by omega,?_⟩
  rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hv M),eq,
    ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hv h)]

theorem quick (hp : (4*M+1).Prime) (hm : M%3=0)
    (hs : 4*d ∣ s+(4*M+1)) (hM : d∣M^2)
    (hit : s∣(4*M+1)+4*d ∨ s∣4*d*(4*M+1)+1) : QuickII M := by
  obtain ⟨h,hh,hs',hiff⟩ := same_label hs
  have hdh := hiff.mpr hM
  have H : ∃ r, DualAt M h r := by
    rcases hit with h1|h2
    · exact ⟨d,hdh,by rwa [hs']⟩
    · obtain ⟨r,hr⟩ := hdh
      rw [mul_comm] at hr
      refine ⟨r,(factor_iff_dual hh hr).mp ⟨⟨r,by rw [hr,mul_comm]⟩,?_⟩⟩
      rwa [hs',mul_right_comm]
  obtain ⟨r,H⟩ := H
  obtain ⟨j,hj,hjm,hf,_⟩ := dual_to_fixed hh H
  exact (residual_shortII_iff hp hm).mp ((fixed_iff_shortII hp).mp ⟨j,r,hj,hjm,hf⟩)

/-- Neither orientation of any divisor of p-1 can be a new hit.
For multiples of four the exclusion reaches the full square of M. -/
theorem exclude (he : 2∣M) (hp : (4*M+1).Prime) (hm : M%3=0) (hn : ¬QuickII M)
    (hg : 0<g) (hs : 4*g ∣ s+(4*M+1))
    (hit : s∣(4*M+1)+g ∨ s∣g*(4*M+1)+1) :
    ¬g ∣ 4*M ∧ (4∣g → ¬g∣4*M^2) := by
  have no4 : 4∣g → ¬g∣4*M^2 := by
    rintro ⟨d,rfl⟩ hd
    exact hn (quick hp hm ((Nat.dvd_mul_left (4*d) 4).trans hs)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hd) hit)
  refine ⟨fun h => ?_,no4⟩
  by_cases h4 : 4∣g
  · exact no4 h4 (h.trans ⟨M,by ring⟩)
  have H : g∣M := by
    obtain ⟨k,hk⟩ := he
    obtain ⟨u,hu⟩ := h
    have h4u : 4∣u := by
      by_contra hu4
      have hh : (g*u)%8=0 := by rw [←hu,hk];omega
      rw [Nat.mul_mod] at hh
      have hg4 : g%8≠0 ∧ g%8≠4 := by omega
      have hu' : u%8≠0 ∧ u%8≠4 := by omega
      have hx : ∀ x y : Fin 8, (x.val*y.val)%8=0 → x.val=0 ∨ x.val=4 ∨ y.val=0 ∨ y.val=4 := by decide
      have := hx ⟨g%8,by omega⟩ ⟨u%8,by omega⟩ hh
      simp [hg4,hu'] at this
    obtain ⟨v,hv⟩ := h4u
    exact ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (by rw [hu,hv]; ring)⟩
  have h1 : 4*g∣s+1 := (Nat.dvd_add_left (Nat.mul_dvd_mul_left 4 H)).mp (by
    rwa [show s+1+4*M=s+(4*M+1) by omega])
  apply hn
  rcases hit with h|h
  · exact Linear.quick_of_divisor hp hm hg (by decide : 0<1) (by simpa using h)
      (by simpa using h1)
  · exact Linear.quick_of_divisor hp hm (by decide : 0<1) hg h (by simpa using h1)

end ESC.ForbiddenPair
