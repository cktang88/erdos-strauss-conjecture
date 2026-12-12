module

public import ESC.FirstExchange

@[expose] public section

namespace ESC.FirstPair

/-- A Type I hit at (u,1), u=4j-1, can give a *fixed* Type II hit at
offset u even when no Type II divisor works at that same linear pair. -/
theorem reverse_fixed {M u j s : ℕ} (hu : u+1 = 4*j) (hj : j ∣ M)
    (hs : s ∣ 4*M+1+u) (hd : 4*u ∣ s+(4*M+1)) :
    Transfer.FixedAt M j (s*j) := by
  have h4 : 4 ∣ s+(4*M+1) := dvd_trans (Nat.dvd_mul_right _ _) hd
  have hc : Nat.Coprime 4 s :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : s % 2 = 1))).pow_left 2
  have hsx : s ∣ M+j := by
    apply hc.symm.dvd_of_dvd_mul_left
    rwa [show 4*(M+j) = 4*M+1+u by omega]
  have huc : Nat.Coprime 4 u :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : u % 2 = 1))).pow_left 2
  unfold Transfer.FixedAt
  rw [show 4*j-1 = u by omega,sq]
  refine ⟨Nat.mul_dvd_mul hsx (Nat.dvd_add hj (dvd_refl _)),huc.symm.dvd_of_dvd_mul_left ?_⟩
  rw [show 4*(M+j+s*j) = s+(4*M+1)+u*(s+1) by
    linarith only [hu,congrArg (s * ·) hu]]
  exact Nat.dvd_add (dvd_trans (Nat.dvd_mul_left u 4) hd) (Nat.dvd_mul_right _ _)

/-- At the first positive product that does not divide M, the orientation
(u,1) is impossible under Type II failure whenever u = 3 modulo 4.
The first nondivisor need not be prime. -/
theorem first_orientation {M u s : ℕ} (hp : (4*M+1).Prime) (hm : M%3 = 0)
    (hu : u%4 = 3) (hall : ∀ m, 0 < m → m < u → m ∣ M)
    (hs : s ∣ 4*M+1+u) (hd : 4*u ∣ s+(4*M+1)) :
    QuickII M := by
  let j := (u+1)/4
  have hj : 0 < j := by unfold j; omega
  have hv := hall j hj (by unfold j; omega)
  have hb := Nat.le_of_dvd (show 0 < M by have := hp.two_le; omega) hv
  exact (Transfer.residual_shortII_iff hp hm).mp ((Transfer.fixed_iff_shortII hp).mp
    ⟨j,s*j,hj,hb,reverse_fixed (by unfold j; omega) hv hs hd⟩)

/-- The other orientation uses qp+1 = 4j(1+qk) where q=4j-1 and M=jk.
An endpoint divisor t of the second factor, or *any* t ≡ 1 modulo q,
would force a dual hit at j. -/
theorem second_orientation {M q j s k : ℕ} (hp : (4*M+1).Prime) (hm : M%3 = 0)
    (hn : ¬ QuickII M) (hq : q+1 = 4*j) (hk : M = j*k)
    (hs : s ∣ q*(4*M+1)+1) (hd : 4*q ∣ s+(4*M+1)) :
    ∃ e t, e ∣ j ∧ t ∣ 1+q*k ∧ s = e*t ∧ 1 < t ∧ t < 1+q*k ∧ ¬ t ≡ 1 [MOD q] := by
  have hj : 0 < j := by omega
  have h4 : 4 ∣ s+(4*M+1) := dvd_trans (Nat.dvd_mul_right _ _) hd
  have hc : Nat.Coprime 4 s :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : s % 2 = 1))).pow_left 2
  have hF : q*(4*M+1)+1 = 4*(j*(1+q*k)) := by rw [hk]; linarith only [hq]
  rw [hF] at hs
  obtain ⟨e,t,he,ht,hst⟩ := Nat.dvd_mul.mp (hc.symm.dvd_of_dvd_mul_left hs)
  have hne : ¬ t ≡ 1 [MOD q] := by
    intro heq
    have hh : 4*j ≡ 1 [MOD q] := by
      rw [← hq]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).add_right 1
    have eq : s ≡ 4*(e*j) [MOD q] := by
      rw [← hst,show 4*(e*j) = e*(4*j) by ring]
      exact (heq.trans hh.symm).mul_left _
    have dd : q ∣ (4*M+1)+4*(e*j) := by
      rw [add_comm]
      exact ((eq.add_right (4*M+1)).dvd_iff (dvd_refl q)).mp (dvd_trans (Nat.dvd_mul_left q 4) hd)
    have hit : Transfer.DualAt M j (e*j) :=
      ⟨by rw [sq]; exact Nat.mul_dvd_mul he (dvd_refl _),by rwa [show 4*j-1 = q by omega]⟩
    obtain ⟨i,hi,hb,hf,_⟩ := Transfer.dual_to_fixed hj hit
    exact hn ((Transfer.residual_shortII_iff hp hm).mp ((Transfer.fixed_iff_shortII hp).mp
      ⟨i,e*j,hi,hb,hf⟩))
  have hb := Nat.le_of_dvd (by omega : 0 < 1+q*k) ht
  have hi := Nat.pos_of_dvd_of_pos ht (by omega : 0 < 1+q*k)
  refine ⟨e,t,he,ht,hst.symm,?_,?_,hne⟩
  · by_contra! h
    exact hne (by rw [show t = 1 by omega])
  · by_contra! h
    apply hne
    rw [show t = 1+q*k by omega,add_comm]
    exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right q k)).add_right 1

/-- The entire test at the least missing product q ≡ 3 mod 4, after
Type II fails. The two extra bounds on s in ShortPair can be kept on
both sides since this is an equivalence for each s separately. -/
theorem first_iff {M q j s k : ℕ} (hp : (4*M+1).Prime) (hm : M%3 = 0)
    (hn : ¬ QuickII M) (hq : q+1 = 4*j) (hk : M = j*k)
    (hall : ∀ m, 0 < m → m < q → m ∣ M) (hmiss : ¬ q ∣ M) :
    (∃ u a : ℕ, 0 < u ∧ 0 < a ∧ u.Coprime a ∧ u*a = q ∧
      s ∣ a*(4*M+1)+u ∧ 4*u*a ∣ s+(4*M+1)) ↔
    (∃ e t, e ∣ j ∧ t ∣ 1+q*k ∧ s = e*t ∧ 1 < t ∧ t < 1+q*k ∧
      ¬ t ≡ 1 [MOD q] ∧ 4*q ∣ s+(4*M+1)) := by
  constructor
  · rintro ⟨u,a,hu,ha,hc,he,hs,hd⟩
    by_cases hu1 : u = 1
    · subst u
      rw [one_mul] at he
      subst a
      rw [mul_one] at hd
      obtain ⟨e,t,he',ht,hs',hl,hb,hne⟩ := second_orientation hp hm hn hq hk hs hd
      exact ⟨e,t,he',ht,hs',hl,hb,hne,hd⟩
    by_cases ha1 : a = 1
    · subst a
      rw [mul_one] at he hd
      rw [one_mul] at hs
      subst u
      exact (hn (first_orientation hp hm (by omega) hall hs hd)).elim
    apply False.elim
    apply hmiss
    rw [← he]
    have hu2 : 1 < u := by omega
    have ha2 : 1 < a := by omega
    exact hc.mul_dvd_of_dvd_of_dvd (hall u hu (by nlinarith)) (hall a ha (by nlinarith))
  · rintro ⟨e,t,he,ht,rfl,_,_,_,hd⟩
    refine ⟨1,q,by decide,by omega,Nat.coprime_one_left _,one_mul _,?_,by simpa using hd⟩
    rw [show q*(4*M+1)+1 = 4*(j*(1+q*k)) by rw [hk]; linarith only [hq]]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul he ht) _

end ESC.FirstPair
