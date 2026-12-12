module

public import ESC.Blocks
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

/-!
# Forcing hits in a consecutive block by positive divisor ratios

A short nonresidue occurs in every block of sufficient length. Positive
divisor ratios of the cofactors turn this occurrence into a completion.
See research/Coupled.md for sources and limitations.
-/

namespace ESC.Coupled

open scoped NumberTheorySymbols

/-- Ratios of actual divisors of b contain every positive Jacobi class. -/
def Covers (t b : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ t → J(d | t) = 1 →
    ∃ u v : ℕ, u ∣ b ∧ v ∣ b ∧ u ≡ d*v [MOD t]

private theorem sign {p t x q : ℕ} (hm : p%4 = 1) (he : p+t = 4*x)
    (ho : Odd q) (hd : q ∣ x) (hj : J(q | p) = -1) :
    J(q | t) = -1 := by
  have ht4 : t%4 = 3 := by omega
  have ht : Odd t := Nat.odd_iff.mpr (by omega)
  have hs : J(p | q) = J(-(t:ℤ) | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(t:ℤ) - p = -((p:ℤ)+t) by ring,dvd_neg]
    exact_mod_cast (show q ∣ p+t by rw [he]; exact dvd_mul_of_dvd_right hd _)
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hm ho, hs, jacobiSym.neg _ ho] at hj
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
  · rwa [ZMod.χ₄_nat_one_mod_four h, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four h ht] at hj
  · rwa [ZMod.χ₄_nat_three_mod_four h, neg_one_mul,
      ← jacobiSym.quadratic_reciprocity_three_mod_four h ht4] at hj

/-- Consume one negative factor, retaining every other occurrence. -/
theorem hit {p t x q : ℕ} (hm : p%4 = 1) (he : p+t = 4*x)
    (ho : Odd q) (hd : q ∣ x) (hj : J(q | p) = -1)
    (hc : Covers t (p*x/q)) : AtOffset p t := by
  let d := t - q%t
  have ht : 0 < t := by omega
  have hsum : t ∣ d+q := by
    refine ⟨1+q/t,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div q t
    have := Nat.mod_lt q ht
    unfold d
    omega
  have hdj : J(d | t) = 1 := by
    have h : J(d | t) = J(-(q:ℤ) | t) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show -(q:ℤ) - d = -((d:ℤ)+q) by ring,dvd_neg]
      exact_mod_cast hsum
    rw [h, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four (by omega : t%4 = 3), sign hm he ho hd hj]
    decide
  obtain ⟨u,v,hu,hv,heq⟩ := hc d (Nat.sub_le _ _) hdj
  have hp : q ∣ p*x := dvd_mul_of_dvd_right hd _
  apply atOffset_of_pair (by omega) he (hu.trans (Nat.div_dvd_of_dvd hp))
    ((Nat.dvd_div_iff_mul_dvd hp).mp hv)
  exact ((heq.add_right (q*v)).dvd_iff (dvd_refl t)).mpr
    (by rw [← add_mul]; exact dvd_mul_of_dvd_left hsum _)

/-- For every consecutive block of q indices, one of the denominators
is divisible by q. Only the corresponding cofactors need ratio coverage. -/
theorem block_hit {M A q : ℕ} (hq : q.Prime) (ho : Odd q) (hj : J(q | 4*M+1) = -1)
    (hc : ∀ i, A ≤ i → i < A+q → q ∣ M+1+i →
      Covers (4*i+3) ((4*M+1)*(M+1+i)/q)) :
    ∃ i, A ≤ i ∧ i < A+q ∧ AtOffset (4*M+1) (4*i+3) := by
  have hdiv := (Nat.dvd_factorial hq.pos (le_refl q)).trans
    (Nat.factorial_dvd_ascFactorial (M+1+A) q)
  obtain ⟨j,hj',hd⟩ := hq.dvd_ascFactorial_iff.mp hdiv
  rw [add_assoc] at hd
  exact ⟨A+j,by omega,by omega,hit (by omega) (by omega) ho hd hj
    (hc (A+j) (by omega) (by omega) hd)⟩

/-- Each positive class has a prime representative larger than B among
the divisors of p+t. The construction imposes no negative classes. -/
def Prepared (p t B : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ t → J(d | t) = 1 →
    ∃ r : ℕ, r.Prime ∧ B < r ∧ r ∣ p+t ∧ r ≡ d [MOD t]

private theorem prepare_one {m a t : ℕ} (hm : 0 < m) (hc : a.Coprime m)
    (ht : 0 < t) (B K : ℕ) :
    ∃ b n : ℕ, 0 < n ∧ b.Coprime n ∧
      ∀ p : ℕ, p ≡ b [MOD n] → p ≡ a [MOD m] ∧
        ∀ d : ℕ, d < K → J(d | t) = 1 →
          ∃ r : ℕ, r.Prime ∧ B < r ∧ r ∣ p+t ∧ r ≡ d [MOD t] := by
  induction K with
  | zero => exact ⟨a,m,hm,hc,fun _ h => ⟨h,by simp⟩⟩
  | succ k ih =>
    obtain ⟨b,n,hn,hb,prev⟩ := ih
    by_cases hj : J((k : ℕ) | t) = 1
    · have : NeZero t := ⟨ht.ne'⟩
      have hkt : k.Coprime t := by
        rw [Nat.Coprime, ← Int.gcd_natCast_natCast]
        by_contra h
        exact (by simpa [hj] using (jacobiSym.eq_zero_iff_not_coprime.mpr h) : False)
      obtain ⟨r,hr,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
        (n+B+t) ht.ne' hkt
      have hco := Nat.coprime_of_lt_prime hn.ne' (by omega : n < r) hpr
      obtain ⟨u,hun,hur⟩ := Nat.chineseRemainder hco.symm b (r-t)
      have hu : u.Coprime n := hun.gcd_eq.trans hb
      have hu' : u.Coprime r := hur.gcd_eq.trans
        ((Nat.coprime_self_sub_left (by omega : t ≤ r)).mpr
          (Nat.coprime_of_lt_prime ht.ne' (by omega) hpr).symm)
      refine ⟨u,n*r,Nat.mul_pos hn hpr.pos,hu.mul_right hu',?_⟩
      intro p hp
      obtain ⟨ha,h⟩ := prev p ((hp.of_dvd (Nat.dvd_mul_right _ _)).trans hun)
      refine ⟨ha,?_⟩
      intro d hd hpos
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | rfl
      · exact h d hlt hpos
      refine ⟨r,hpr,by omega,?_,hmod⟩
      have eq := ((hp.of_dvd (Nat.dvd_mul_left _ _)).trans hur).add_right t
      rw [Nat.sub_add_cancel (by omega)] at eq
      exact (eq.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    · refine ⟨b,n,hn,hb,?_⟩
      intro p hp
      obtain ⟨ha,h⟩ := prev p hp
      refine ⟨ha,?_⟩
      intro d hd hpos
      have hne : d ≠ k := by rintro rfl; contradiction
      exact h d (by omega) hpos

/-- Any reduced progression admits a reduced refinement preparing every
offset in a prescribed block. -/
theorem prepare {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) (B H : ℕ) :
    ∃ b n : ℕ, 0 < n ∧ b.Coprime n ∧
      ∀ p : ℕ, p ≡ b [MOD n] → p ≡ a [MOD m] ∧
        ∀ i < H, Prepared p (4*i+3) B := by
  induction H with
  | zero => exact ⟨a,m,hm,ha,fun _ h => ⟨h,by simp⟩⟩
  | succ H ih =>
    obtain ⟨b,n,hn,hb,prev⟩ := ih
    obtain ⟨u,v,hv,hu,h⟩ := prepare_one hn hb (show 0 < 4*H+3 by omega) B (4*H+4)
    refine ⟨u,v,hv,hu,?_⟩
    intro p hp
    obtain ⟨h',hs⟩ := h p hp
    obtain ⟨ha',hprev⟩ := prev p h'
    refine ⟨ha',?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hprev i hlt
    exact fun d hd => hs d (by omega)

theorem Prepared.covers {p t x q B : ℕ} (h : Prepared p t B)
    (he : p+t = 4*x) (hB : 4 ≤ B) (hq : q.Prime) (hle : q ≤ B)
    (hd : q ∣ x) : Covers t (p*x/q) := by
  intro d hdt hj
  obtain ⟨r,hr,hrB,hrd,hrm⟩ := h d hdt hj
  have hrx := (Nat.coprime_of_lt_prime (by decide : 4 ≠ 0) (by omega) hr).dvd_of_dvd_mul_left
    (he ▸ hrd : r ∣ 4*x)
  refine ⟨r,1,?_,one_dvd _,by simpa using hrm⟩
  rw [Nat.dvd_div_iff_mul_dvd (dvd_mul_of_dvd_right hd p)]
  exact dvd_mul_of_dvd_right
    (((Nat.coprime_primes hq hr).mpr (by omega)).mul_dvd_of_dvd_of_dvd hd hrx) _

/-- The location of the negative prime factor is not needed in advance.
The bound B separates it from the prime representatives of the positive classes. -/
theorem binomial_hit {M H B q : ℕ} (hB : 4 ≤ B)
    (ready : ∀ i < H, Prepared (4*M+1) (4*i+3) B)
    (hq : q.Prime) (ho : Odd q) (hle : q ≤ B) (hj : J(q | 4*M+1) = -1)
    (hd : q ∣ (M+H).choose H) : ∃ i < H, AtOffset (4*M+1) (4*i+3) := by
  have hd' : q ∣ (M+1).ascFactorial H := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨i,hi,hx⟩ := hq.dvd_ascFactorial_iff.mp hd'
  exact ⟨i,hi,hit (by omega) (by omega) ho hx hj
    ((ready i hi).covers (by omega) hB hq hle hx)⟩

/-- Arbitrarily long finite runs of blocks, with a hit in every nineteen
consecutive positions. The block length is specific to the constructed family. -/
theorem frequent_19 (H N : ℕ) :
    ∃ M : ℕ, (4*M+1).Prime ∧ N < 4*M+1 ∧ H ≤ M ∧ (4*M+1)%840 = 169 ∧
      ∀ A : ℕ, A+19 ≤ H → ∃ i, A ≤ i ∧ i < A+19 ∧ AtOffset (4*M+1) (4*i+3) := by
  obtain ⟨u,v,hv,hu,step⟩ := prepare (show 0 < 15960 by decide)
    (show Nat.Coprime 944329 15960 by decide) 19 H
  obtain ⟨p,hbig,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (N+4*H) hv.ne' hu
  obtain ⟨hbase,ready⟩ := step p hmod
  have he : p%840 = 169 := hbase.of_dvd (by decide : 840 ∣ 15960)
  obtain ⟨M,hM⟩ : ∃ M, p = 4*M+1 := ⟨p/4,by omega⟩
  subst p
  have hJ : J((19:ℕ) | 4*M+1) = -1 := by
    rw [jacobiSym.mod_right' 19 (Nat.odd_iff.mpr (by omega)),
      show (4*M+1) % (4*19) = 10 + 19*1 from hbase.of_dvd (by decide : 4*19 ∣ 15960)]
    norm_num
  refine ⟨M,hp,by omega,by omega,he,?_⟩
  intro A hA
  apply block_hit (by decide) (by decide) hJ
  intro i _ hi hd
  exact Prepared.covers (ready i (by omega)) (by omega) (by decide) (by decide) le_rfl hd

end ESC.Coupled
