module

public import ESC.Character
public import ESC.Saturation
public import Mathlib.Algebra.BigOperators.Associated
public import ESC.SieveDepth
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

/-!
# Prime factors in a block of prescribed denominators

At primes with an initial run of quadratic residues, every success in the
block consumes two nonresidue prime occurrences in a binomial coefficient.
See research/Blocks.md for the obstruction to forcing these by factor counts.
-/

namespace ESC.Blocks

open scoped NumberTheorySymbols

/-- Number of nonresidue prime factors, counted with multiplicity. -/
def negativeCount (p x : ℕ) : ℕ :=
  (x.primeFactorsList.filter fun q : ℕ => J(q | p) == -1).length

private theorem count_mul {a b : ℕ} (p : ℕ) (ha : 0 < a) (hb : 0 < b) :
    negativeCount p (a*b) = negativeCount p a + negativeCount p b := by
  unfold negativeCount
  rw [((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').filter _).length_eq,
    List.filter_append, List.length_append]

private theorem count_pos {p b : ℕ} (hb : 0 < b) (h : J(b | p) = -1) :
    0 < negativeCount p b := by
  have hp : (b.primeFactorsList.map (fun q : ℕ => J(q | p))).prod = -1 := by
    have he := jacobiSym.list_prod_left (l := b.primeFactorsList.map Nat.cast) (n := p)
    rw [List.map_map, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hb.ne'] at he
    exact he.symm.trans h
  obtain ⟨q, hq, hneg⟩ := List.mem_map.mp (List.neg_one_mem_of_prod_eq_neg_one hp)
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hq, by simpa using hneg⟩)

/-- A completable denominator of positive character needs at least two
nonresidue prime occurrences. They can be the same prime. -/
theorem two_of_complete {p x : ℕ} (hp : p.Prime) (hm : p%8 = 1)
    (hx : 0 < x) (hlt : x < p) (hj : J(x | p) = 1) (hs : Completes p x) :
    2 ≤ negativeCount p x := by
  obtain ⟨q,hq,_,⟨b,rfl⟩,hneg⟩ := nonresidue_factor hp hm hx hlt hs
  have hb := Nat.pos_of_mul_pos_left hx
  rw [Nat.cast_mul, jacobiSym.mul_left, hneg] at hj
  rw [count_mul p hq.pos hb]
  have := count_pos hb (show J(b | p) = -1 by omega)
  have := count_pos hq.pos hneg
  omega

/-- Zero-based indices of successes among M+1 through M+H. -/
noncomputable def completed (M H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range H).filter fun i => Completes (4*M+1) (M+1+i)

/-- A simultaneous upper bound for every block with the stated character hypotheses. -/
theorem paired_block_bound {M H : ℕ} (hp : (4*M+1).Prime) (hm : (4*M+1)%8 = 1)
    (hH : H ≤ M) (hsmall : ∀ d : ℕ, 0 < d → d ≤ 4*H → J(d | 4*M+1) = 1) :
    2 * (completed M H).card ≤ negativeCount (4*M+1) ((M+H).choose H) := by
  classical
  have hfac : negativeCount (4*M+1) H.factorial = 0 := by
    unfold negativeCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactorsList hq
    have hu := (Nat.Prime.dvd_factorial hq').mp (Nat.dvd_of_mem_primeFactorsList hq)
    simp [hsmall q hq'.pos (by omega)]
  have hmain : 2 * (completed M H).card ≤ negativeCount (4*M+1) ((M+1).ascFactorial H) := by
    clear hfac
    induction H with
    | zero => simp [completed, negativeCount]
    | succ H ih =>
      have prev := ih (by omega) (fun d hd h => hsmall d hd (by omega))
      rw [Nat.ascFactorial_succ, count_mul _ (show 0 < M+1+H by omega) (Nat.ascFactorial_pos M H)]
      unfold completed at *
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : Completes (4*M+1) (M+1+H)
      · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
        have hJ : J((M+1+H : ℕ) | 4*M+1) = 1 := by
          have hmod : J((4:ℤ)*(M+1+H : ℕ) | 4*M+1) = J((4*H+3 : ℕ) | 4*M+1) := by
            apply jacobiSym.mod_left'
            apply Int.modEq_iff_dvd.mpr
            push_cast
            exact ⟨-1, by ring⟩
          rw [jacobiSym.mul_left, jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),
            one_mul] at hmod
          exact hmod.trans (hsmall _ (by omega) (by omega))
        have := two_of_complete hp hm (by omega) (by omega) hJ h
        omega
      · rw [ite_eq_right h]
        omega
  rw [Nat.ascFactorial_eq_factorial_mul_choose, count_mul _ (Nat.factorial_pos _)
    (Nat.choose_pos (by omega)), hfac, zero_add] at hmain
  exact hmain

/-- A set of neutral primes dividing a shifted integer. -/
def Neutral (p t B : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, q.Prime ∧ B < q ∧ q ≡ 1 [MOD t] ∧ q ∣ p+t

private theorem add_neutral {m a t : ℕ} (hm : 0 < m) (ha : a.Coprime m)
    (ht : 0 < t) (B K : ℕ) :
    ∃ b n : ℕ, 0 < n ∧ b.Coprime n ∧ ∃ S : Finset ℕ, S.card = K ∧
      (∀ q ∈ S, q ≤ n) ∧
      ∀ p : ℕ, p ≡ b [MOD n] → p ≡ a [MOD m] ∧ Neutral p t B S := by
  induction K with
  | zero => exact ⟨a, m, hm, ha, ∅, rfl, by simp, fun _ h => ⟨h, by simp [Neutral]⟩⟩
  | succ K ih =>
    obtain ⟨b,n,hn,hb,S,hS,hs,h⟩ := ih
    obtain ⟨q, hq, hprime, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (n+B+t) ht.ne' (Nat.coprime_one_left _)
    have hco := Nat.coprime_of_lt_prime hn.ne' (by omega : n < q) hprime
    obtain ⟨u, hun, huq⟩ := Nat.chineseRemainder hco.symm b (q-t)
    have hcu : u.Coprime n := hun.gcd_eq.trans hb
    have hcq : u.Coprime q := huq.gcd_eq.trans
      ((Nat.coprime_self_sub_left (by omega : t ≤ q)).mpr
        (Nat.coprime_of_lt_prime ht.ne' (by omega) hprime).symm)
    have hnot : q ∉ S := fun hq' => by have := hs q hq'; omega
    refine ⟨u,n*q,Nat.mul_pos hn hprime.pos,hcu.mul_right hcq,insert q S,
      by rw [Finset.card_insert_of_notMem hnot, hS],?_,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Nat.le_mul_of_pos_left _ hn
      exact (hs _ hr).trans (Nat.le_mul_of_pos_right _ hprime.pos)
    intro p hp
    obtain ⟨hpa,hprev⟩ := h p ((hp.of_dvd (Nat.dvd_mul_right n q)).trans hun)
    refine ⟨hpa,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · refine ⟨hprime,by omega,hmod,?_⟩
      have eq := ((hp.of_dvd (Nat.dvd_mul_left _ _)).trans huq).add_right t
      rw [Nat.sub_add_cancel (by omega)] at eq
      exact (eq.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    exact hprev r hr

private theorem all_neutral {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m)
    (B K H : ℕ) :
    ∃ b n : ℕ, 0 < n ∧ b.Coprime n ∧
      ∀ p : ℕ, p ≡ b [MOD n] → p ≡ a [MOD m] ∧
        ∀ i < H, ∃ S : Finset ℕ, S.card = K ∧ Neutral p (4*i+3) B S := by
  induction H with
  | zero => exact ⟨a,m,hm,ha,fun _ h => ⟨h, by simp⟩⟩
  | succ H ih =>
    obtain ⟨b,n,hn,hb,h⟩ := ih
    obtain ⟨u,v,hv,hu,S,hS,_,hf⟩ := add_neutral hn hb (show 0 < 4*H+3 by omega) B K
    refine ⟨u,v,hv,hu,?_⟩
    intro p hp
    obtain ⟨h',hs⟩ := hf p hp
    obtain ⟨ha',hprev⟩ := h p h'
    refine ⟨ha',?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact hprev i hlt
    exact ⟨S,hS,hs⟩

private theorem symbol_neutral {M i q : ℕ} (hq : q.Prime) (hbig : 4 < q)
    (hmod : q ≡ 1 [MOD 4*i+3]) (hd : q ∣ (4*M+1)+(4*i+3)) :
    q ∣ M+1+i ∧ J(q | 4*M+1) = 1 := by
  have hdiv : q ∣ M+1+i := by
    apply (Nat.coprime_of_lt_prime (by decide) hbig hq).dvd_of_dvd_mul_left
    rwa [show 4 * (M+1+i) = (4*M+1)+(4*i+3) by omega]
  have hJ : J((q : ℕ) | 4*i+3) = 1 := by
    have h : J((q : ℕ) | 4*i+3) = J(1 | 4*i+3) := by
      apply jacobiSym.mod_left'
      exact_mod_cast (show q % (4*i+3) = 1 % (4*i+3) from hmod)
    rw [h, jacobiSym.one_left]
  have ho := hq.odd_of_ne_two (by omega)
  have hs : J(((4*M+1:ℕ) : ℤ) | q) = J(-((4*i+3:ℕ) : ℤ) | q) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -((4*i+3:ℕ) : ℤ) - (4*M+1 : ℕ) = -((4*M+1 : ℕ)+(4*i+3 : ℕ) : ℤ) by ring,
      dvd_neg]
    exact_mod_cast hd
  refine ⟨hdiv,?_⟩
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four (show (4*M+1)%4 = 1 by omega) ho,
    hs, jacobiSym.neg _ ho]
  have ht : Odd (4*i+3) := Nat.odd_iff.mpr (by omega)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four h ht, hJ]
  · rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul,
      ← jacobiSym.quadratic_reciprocity_three_mod_four h (show (4*i+3)%4 = 3 by omega), hJ]

/-- Arbitrarily many distinct large prime divisors can be forced at *every*
denominator of a prescribed block, simultaneously at arbitrarily large
solvable primes. All these forced factors are 1 modulo the respective
offset and quadratic residues modulo the input. No assertion about
absence of other factors or other completions is made. -/
theorem rich_blocks (H B K N : ℕ) :
    ∃ M : ℕ, (4*M+1).Prime ∧ N < 4*M+1 ∧ (4*M+1)%840 = 1 ∧ Sol (4*M+1) ∧
      H ≤ M ∧ (∀ d : ℕ, 0 < d → d ≤ 4*H+B → J(d | 4*M+1) = 1) ∧
      2 * (completed M H).card ≤ negativeCount (4*M+1) ((M+H).choose H) ∧
      ∀ i < H, ∃ S : Finset ℕ, S.card = K ∧ ∀ q ∈ S, q.Prime ∧ 4*H+B < q ∧
        q ∣ M+1+i ∧ q ≡ 1 [MOD 4*i+3] ∧ J(q | 4*M+1) = 1 := by
  let L := 840 * (4*H+B).factorial
  have hL : 0 < L := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨a,ha,_,_,haL,_,⟨s,hs,hs4,_⟩,_⟩ := unbounded_sieve_parameters (4*H+B) 0
  have has : a.Coprime s :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)).of_dvd_right hs
  have hac : a.Coprime L := haL.gcd_eq.trans (Nat.coprime_one_left _)
  have hs' : 0 < s := Nat.pos_of_dvd_of_pos hs (by omega)
  obtain ⟨u,v,hv,hu,step⟩ := all_neutral (Nat.mul_pos hL hs') (hac.mul_right has) (4*H+B+4) K H
  obtain ⟨p,hbig,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (N+4*H) hv.ne' hu
  obtain ⟨hpa,hS⟩ := step p hmod
  have hpL : p ≡ 1 [MOD L] := (hpa.of_dvd (Nat.dvd_mul_right _ _)).trans haL
  have h840 : p%840 = 1 := hpL.of_dvd (Nat.dvd_mul_right 840 _)
  have hps : s ∣ p+1 := (((hpa.of_dvd (Nat.dvd_mul_left s L)).add_right 1).dvd_iff
    (dvd_refl _)).mpr hs
  have sol : Sol p := sol_of_sieve hp.pos
    ⟨1,1,s,by decide,by decide,by simpa using hps,Or.inl (by simpa using hs4)⟩
  obtain ⟨M,hM⟩ : ∃ M, p = 4*M+1 := ⟨p/4,by omega⟩
  subst p
  have hsmall : ∀ d : ℕ, 0 < d → d ≤ 4*H+B → J(d | 4*M+1) = 1 := by
    intro d hd h
    have hmd := hpL.of_dvd (Nat.mul_dvd_mul (by decide : 4 ∣ 840) (Nat.dvd_factorial hd h))
    rw [jacobiSym.mod_right' d (Nat.odd_iff.mpr (by omega)),
      show (4*M+1) % (4*d) = 1 % (4*d) from hmd,
      ← jacobiSym.mod_right' d (by decide : Odd 1), jacobiSym.one_right]
  refine ⟨M,hp,by omega,h840,sol,by omega,hsmall,paired_block_bound hp (by omega)
    (by omega) (fun d hd h => hsmall d hd (by omega)),?_⟩
  intro i hi
  obtain ⟨S,hsz,hs⟩ := hS i hi
  refine ⟨S,hsz,?_⟩
  intro q hq
  obtain ⟨hq,hlarge,h1,hd⟩ := hs q hq
  obtain ⟨hdiv,hJ⟩ := symbol_neutral hq (by omega) h1 hd
  exact ⟨hq,by omega,hdiv,h1,hJ⟩

private theorem unit_residue_of_dvd_prod {t d : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≡ 1 [MOD t]) (hd : d ∣ ∏ q ∈ S, q) :
    (d : ZMod t) = 1 := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at hd
    simp [hd]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨hprime,hmod⟩ := hS q (Finset.mem_insert_self _ _)
    rw [Nat.cast_mul, ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) hv, mul_one]
    rcases (Nat.dvd_prime hprime).mp hu with rfl | rfl
    · exact Nat.cast_one
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod).trans Nat.cast_one

/-- Remove all selected factors jointly, preserving the exact divisor support.
This applies both to x and to p*x in the preceding construction. -/
theorem delete_neutral {b t : ℕ} {S : Finset ℕ} (hb : 0 < b)
    (hS : ∀ q ∈ S, q.Prime ∧ q ∣ b ∧ q ≡ 1 [MOD t]) :
    ∃ c : ℕ, 0 < c ∧ b = (∏ q ∈ S, q)*c ∧ divisorSupport t b = divisorSupport t c := by
  obtain ⟨c,hc⟩ := Finset.prod_primes_dvd b (s := S)
    (fun q hq => (hS q hq).1.prime) (fun q hq => (hS q hq).2.1)
  have hc' := Nat.pos_of_mul_pos_left (hc ▸ hb : 0 < (∏ q ∈ S, q)*c)
  refine ⟨c,hc',hc,?_⟩
  ext a
  simp [divisorSupport, Nat.mem_divisors, hb.ne', hc'.ne']
  constructor
  · rintro ⟨d,hd,rfl⟩
    rw [hc] at hd
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    refine ⟨v,hv,?_⟩
    rw [Nat.cast_mul,unit_residue_of_dvd_prod
      (fun q hq => ⟨(hS q hq).1,(hS q hq).2.2⟩) hu,one_mul]
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d,hd.trans ⟨_,hc.trans (mul_comm ..)⟩,rfl⟩

end ESC.Blocks
