module

public import ESC.TwoShift
public import ESC.SieveDepth

@[expose] public section

/-!
# Obstruction to descending a Type II modulus to its prime factors

A small representative of -p/4 fixes the divisibility test even when
the proposed replacement divisor ranges over the entire square.
-/

namespace ESC.Multipliers

open Transfer TwoShift

variable {h q d r M : ℕ}

private theorem small_residue (he : q+1 = 4*h)
    (hr : 0 < r) (hlt : r < q) (hb : r^2+1 < q+3*r)
    (hd : d ∣ h^2) (hc : r ≡ d [MOD q]) : r ∣ h^2 := by
  have hrle : r ≤ d := by
    have : r = d % q := by rw [← Nat.mod_eq_of_lt hlt]; exact hc
    exact this.trans_le (Nat.mod_le _ _)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hrle).mp hc
  have eq : d = r+q*t := by omega
  by_cases ht0 : t = 0
  · rw [ht0,mul_zero,add_zero] at eq
    exact eq ▸ hd
  have ht1 : 1 ≤ t := by omega
  have hh : 0 < h := by omega
  have hu := Nat.le_of_dvd (show 0 < h^2 by positivity) hd
  have htq : t < q := by
    by_contra! low
    have hq : h ≤ q := by omega
    linarith only [eq,hu,Nat.mul_le_mul_left q low,Nat.pow_le_pow_left hq 2,hr]
  have ex : d+t = r+4*h*t := by linarith only [eq,congrArg (· * t) he]
  have sq : d ∣ (4*h*t)^2 := by
    rw [mul_pow,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  rcases lt_trichotomy r t with lt|same|gt
  · have div : d ∣ (t-r)^2 := by
      have e : t-r+d = 4*h*t := by omega
      have c : t-r ≡ 4*h*t [MOD d] := by rw [← e]; unfold Nat.ModEq; simp
      exact ((c.pow 2).dvd_iff (dvd_refl _)).mpr sq
    have low := Nat.le_of_dvd (show 0 < (t-r)^2 from pow_pos (by omega) _) div
    have up := Nat.pow_le_pow_left (Nat.sub_le t r) 2
    linarith only [low,up,eq,hr,Nat.mul_lt_mul_of_pos_right htq ht1]
  · apply dvd_trans _ hd
    rw [eq,← same]
    exact Nat.dvd_add (dvd_refl _) (Nat.dvd_mul_left _ _)
  · have div : d ∣ (r-t)^2 := by
      have e : r-t+4*h*t = d := by omega
      apply (Nat.dvd_add_left (Nat.dvd_mul_right d (2*(4*h*t)))).mp
      rw [show (r-t)^2+d*(2*(4*h*t)) = d^2+(4*h*t)^2 by rw [← e]; ring]
      exact Nat.dvd_add (dvd_pow_self _ (by decide)) sq
    have low := Nat.le_of_dvd (show 0 < (r-t)^2 from pow_pos (by omega) _) div
    have up := Nat.pow_le_pow_left (show r-t ≤ r-1 by omega) 2
    have e : r-1+1 = r := by omega
    linarith only [low,up,eq,hb,Nat.le_mul_of_pos_right q ht1,congrArg (· ^ 2) e,e]

/-- With a sufficiently small representative, changing the divisor at a
fixed modulus cannot cure failure of the square divisibility. -/
theorem forced_divisor (he : q+1 = 4*h)
    (hr : 0 < r) (hlt : r < q) (hb : r^2+1 < q+3*r)
    (hp : q ∣ 4*M+1+4*r) (hit : DualAt M h d) : r ∣ h^2 := by
  have hf := hit.2
  rw [show 4*h-1 = q by omega] at hf
  have hc : q.Coprime (4*h) := by rw [← he]; simp
  apply small_residue he hr hlt hb hit.1
  apply Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_right (Nat.dvd_mul_right 4 h))
  exact Nat.ModEq.add_left_cancel' (4*M+1)
    ((Nat.modEq_zero_iff_dvd.mpr hp).trans (Nat.modEq_zero_iff_dvd.mpr hf).symm)

/-- Strictness is necessary already for the prime 109. -/
theorem equality_case :
    Nat.Prime 109 ∧ 6^2+1 = 19+3*6 ∧ 19 ∣ 109+4*6 ∧
    ¬ 6 ∣ 5^2 ∧ DualAt 27 5 25 := by
  refine ⟨by norm_num,?_⟩
  unfold DualAt
  decide

private theorem choose_prime {l L : ℕ} (hl : l.Prime) (hL : 840 ∣ L)
    (hpos : 840 ≤ L) (large : L < l) (K : ℕ) :
    ∃ M, (4*M+1).Prime ∧ K < 4*M+1 ∧ (4*M+1) ≡ 1 [MOD L] ∧ l^3 ∣ 4*M+1+28 := by
  have hc := ((Nat.coprime_of_lt_prime (by omega : L ≠ 0) large hl).pow_left 3).symm
  have hn : 0 < l := hl.pos
  have hl3 : 28 ≤ l^3 := by
    have := Nat.pow_le_pow_left (hpos.trans large.le) 3
    omega
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc 1 (l^3-28)
  have hc₁ : b.Coprime L := by rw [Nat.coprime_iff_gcd_eq_one,hb.gcd_eq]; simp
  have hc₂ : b.Coprime (l^3) := by
    rw [Nat.coprime_iff_gcd_eq_one,hb'.gcd_eq,← Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_comm, Nat.coprime_self_sub_right hl3]
    exact (Nat.coprime_of_lt_prime (by decide : 28 ≠ 0) (by omega) hl).pow_left 3
  have hL0 : 0 < L := by omega
  obtain ⟨p,hK,hp,hc'⟩ := Nat.forall_exists_prime_gt_and_modEq K
    (by positivity : L*l^3 ≠ 0) (hc₁.mul_right hc₂)
  have h₁ : p ≡ 1 [MOD L] := (hc'.of_dvd (Nat.dvd_mul_right _ _)).trans hb
  have h₂ := ((hc'.of_dvd (Nat.dvd_mul_left _ _)).trans hb').add_right 28
  rw [Nat.sub_add_cancel hl3] at h₂
  have : p % 840 = 1 := h₁.of_dvd hL
  refine ⟨p/4,?_⟩
  rw [show 4*(p/4)+1 = p by omega]
  exact ⟨hp,hK,h₁,(h₂.dvd_iff (dvd_refl _)).mpr (dvd_refl _)⟩

private theorem proper_factor {l a : ℕ} (hl : l.Prime) (hm : l % 28 = 3)
    (ha : 0 < a) (hd : (4*a-1) ∣ l^3) (lt : 4*a-1 < l^3) :
    l+1 = 4*a := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hl).mp hd
  have h4 : l^2 ≡ 1 [MOD 4] := ((show l ≡ 3 [MOD 4] from
    (show l ≡ 3 [MOD 28] from hm).of_dvd (by decide)).pow 2).trans (by decide)
  change l^2 % 4 = 1 at h4
  interval_cases i <;> first | omega | simp only [pow_zero,pow_one] at he; omega

/-- For unbounded primes l, infinitely many primes p ≡ 1 (mod 840)
have a successful common factor l³ of both forms. No proper divisor
of l³ can work as a dual modulus, even after changing the excess.
All dual moduli through N fail at the same prime. -/
theorem prime_cube_obstruction (N : ℕ) :
    ∃ l : ℕ, l.Prime ∧ N < l ∧ l % 28 = 3 ∧
    ∀ K : ℕ, ∃ M h w, (4*M+1).Prime ∧ K < 4*M+1 ∧ (4*M+1) % 840 = 1 ∧
      0 < h ∧ 4*h-1 = l^3 ∧ h^2 = 7*w ∧
      DualAt M h 7 ∧ FactorAt M w h ∧
      (∀ a d, 0 < a → 4*a-1 ≤ N → ¬ DualAt M a d) ∧
      ∀ a d, 0 < a → (4*a-1) ∣ l^3 → 4*a-1 < l^3 → ¬ DualAt M a d := by
  let L := 840*N.factorial
  have hL : 840 ∣ L := Nat.dvd_mul_right _ _
  have hpos : 840 ≤ L := Nat.le_mul_of_pos_right _ N.factorial_pos
  obtain ⟨l,hi,hl,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max N L)
    (by decide : 28 ≠ 0) (by decide : Nat.Coprime 3 28)
  have hmod : l % 28 = 3 := hm
  refine ⟨l,hl,by omega,hmod,?_⟩
  intro K
  obtain ⟨M,hp,hK,hL',h₂⟩ := choose_prime hl hL hpos (by omega) K
  have h₁ : (4*M+1) % 840 = 1 := hL'.of_dvd hL
  have hcube : 28 ∣ l^3+1 :=
    (((hm.pow 3).add_right 1).dvd_iff (dvd_refl _)).mpr (by decide)
  obtain ⟨b,hb⟩ := hcube
  let h := 7*b
  have hh : 0 < h := by unfold h; omega
  have he : 4*h-1 = l^3 := by unfold h; omega
  have hd : 7 ∣ h^2 := dvd_pow (Nat.dvd_mul_right _ _) (by decide)
  have hit : DualAt M h 7 := ⟨hd,by rw [he]; exact h₂⟩
  obtain ⟨w,hw⟩ := hd
  refine ⟨M,h,w,hp,hK,h₁,hh,he,hw,hit,(factor_iff_dual hh hw).mpr hit,?_⟩
  constructor
  · intro a d ha hs hit'
    have hc := hL'.of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_factorial
        (show 0 < 4*a-1 by omega) hs) 840)
    have hv : DualAt 0 a d := ⟨hit'.1,((hc.add_right (4*d)).dvd_iff (dvd_refl _)).mp hit'.2⟩
    obtain ⟨j,hj,hj',_⟩ := dual_to_fixed ha hv
    omega
  intro a d ha hf lt fail
  have e := proper_factor hl hmod ha hf lt
  have hp' : l ∣ 4*M+1+4*7 := dvd_trans (dvd_pow_self l (by decide : 3 ≠ 0)) h₂
  have hdiv := forced_divisor e (by decide : 0 < 7) (by omega) (by omega) hp' fail
  have := (by decide : Nat.Prime 7).dvd_of_dvd_pow hdiv
  omega

end ESC.Multipliers
