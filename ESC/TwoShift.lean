module

public import ESC.Transfer

@[expose] public section

/-!
# A third short search for Type II

When the first two searches both miss, test factors of 4pw+1 for small w.
The first omitted indices of the fixed and dual rows may differ.
-/

namespace ESC.TwoShift

open CrossShift Transfer

variable {M m n h j r w W : ℕ}

/-- Test an actual divisor of 4pw+1, with p = 4M+1. -/
def FactorAt (M w h : ℕ) : Prop :=
  w ∣ h^2 ∧ (4*h-1) ∣ 4*(4*M+1)*w+1

/-- Change which of the two complementary divisors of h² is specified. -/
theorem factor_iff_dual (hh : 0 < h) (hr : h^2 = r*w) :
    FactorAt M w h ↔ DualAt M h r := by
  have hs : 4*h-1+1 = 4*h := by omega
  have hc : (4*h-1).Coprime (4*h) := by
    conv_rhs => rw [← hs]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hw : w ∣ h^2 := ⟨r,by rw [hr,mul_comm]⟩
  have hcw := ((hc.of_dvd_right (Nat.dvd_mul_left h 4)).pow_right 2).of_dvd_right hw
  have hcf := (hc.of_dvd_right (Nat.dvd_mul_right 4 h)).mul_right hcw
  have eq : 4*w*(4*M+1+4*r) = 4*(4*M+1)*w+1 + (4*h-1)*(4*h+1) := by
    linarith only [hr,congrArg (· * (4*h+1)) hs]
  unfold FactorAt DualAt
  rw [and_iff_right hw, and_iff_right (show r ∣ h^2 from ⟨w,hr⟩),
    ← hcf.dvd_mul_left (n := 4*M+1+4*r), eq,
    ← Nat.dvd_add_iff_left (Nat.dvd_mul_right (4*h-1) (4*h+1))]

/-- The two multipliers of p are h,k. Their sum and product are controlled
by the same w, even with the order of h and k unspecified. -/
theorem paired (c : Cert M j h r) (hr : h^2 = r*w) {k : ℕ}
    (prod : (M+j)*h = r*k) :
    h*k = w*(M+j) ∧ h+k+w = 4*j*w := by
  have hh := c.factor
  have he : h*k = w*(M+j) := by
    apply Nat.eq_of_mul_eq_mul_left c.excess
    linarith only [congrArg (· * h) prod, congrArg (· * (M+j)) hr]
  refine ⟨he, Nat.eq_of_mul_eq_mul_left hh ?_⟩
  linarith only [he,hr,congrArg (· * w) c.balance]

/-- A simultaneous miss forces w to be small. -/
theorem remaining_bound {k : ℕ} (hn : 0 < n)
    (hj : m ≤ j) (hh : n ≤ h) (hk : n ≤ k)
    (prod : h*k = w*(M+j)) (sum : h+k+w = 4*j*w) :
    4*n*m*w ≤ (M+m+n)*w + n^2 := by
  have hab : h*n+k*n ≤ h*k+n^2 := by nlinarith only [hh,hk]
  have hstep := Nat.mul_le_mul_right w (Nat.mul_le_mul_right (4*n-1) hj)
  have he : 4*n-1+1 = 4*n := by omega
  linarith only [hab,prod,hstep,congrArg (· * n) sum,
    congrArg (· * (j*w)) he,congrArg (· * (m*w)) he]

/-- It suffices to look for a smaller factor at least 4n-1. -/
def PairAt (M m n w h k : ℕ) : Prop :=
  n ≤ h ∧ h ≤ k ∧ 4*m*w ≤ h+k+w ∧ w ∣ h^2 ∧
    4*(4*M+1)*w+1 = (4*h-1)*(4*k-1)

private theorem ordered_pair {k : ℕ} (hn : 0 < n) (hj : m ≤ j)
    (hh : n ≤ h) (hk : n ≤ k) (hw : w ∣ h^2)
    (prod : h*k = w*(M+j)) (sum : h+k+w = 4*j*w) :
    ∃ a b, PairAt M m n w a b := by
  have low : 4*m*w ≤ h+k+w := by
    rw [sum]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
  have pair : 4*(4*M+1)*w+1 = (4*h-1)*(4*k-1) := by
    have eh : 4*h-1+1 = 4*h := by omega
    have ek : 4*k-1+1 = 4*k := by omega
    linarith only [prod,sum,eh,congrArg (· * (4*k)) eh,congrArg (· * (4*h-1)) ek]
  rcases le_total h k with le | le
  · exact ⟨h,k,hh,le,low,hw,pair⟩
  have hd : w ∣ h+k := (Nat.dvd_add_left (dvd_refl w)).mp
    (by rw [sum]; exact Nat.dvd_mul_left _ _)
  have hd' : w ∣ h*k := ⟨_,prod⟩
  have hk' : w ∣ k^2 := by
    apply (Nat.dvd_add_right hd').mp
    rw [show h*k+k^2 = (h+k)*k by ring]
    exact dvd_mul_of_dvd_left hd _
  exact ⟨k,h,hk,le,by rwa [add_comm k h],hk',by rwa [mul_comm (4*k-1)]⟩

/-- A fixed row, a dual row, and a factorization search. Both row limits
are exclusive. The factorization limit is inclusive and may be zero. -/
def ThreeRows (M m n W : ℕ) : Prop :=
  (∃ j r, 0 < j ∧ j < m ∧ j ≤ M ∧ FixedAt M j r) ∨
  (∃ h r, 0 < h ∧ h < n ∧ DualAt M h r) ∨
  (∃ w h k, 0 < w ∧ w ≤ W ∧ PairAt M m n w h k)

private theorem small_w (hcut : (M+m+n)*(W+1) + n^2 < 4*n*m*(W+1))
    (hw : 4*n*m*w ≤ (M+m+n)*w + n^2) : w ≤ W := by
  by_contra! high
  have hlt : M+m+n ≤ 4*n*m := by
    by_contra! low
    have := Nat.mul_le_mul_right (W+1) low.le
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show W+1 ≤ w from high)
  linarith only [hcut,hw,Nat.mul_le_mul_right t hlt]

/-- A positive answer is valid even below the complete search limits. -/
theorem ThreeRows.shortII (hp : (4*M+1).Prime) (hn : 0 < n)
    (hits : ThreeRows M m n W) : ShortII M := by
  apply (fixed_iff_shortII hp).mp
  rcases hits with ⟨j,r,hj,_,hjm,hit⟩ | ⟨h,r,hh,_,hit⟩ | ⟨w,h,k,_,_,hnH,_,_,hdiv,eq⟩
  · exact ⟨j,r,hj,hjm,hit⟩
  · obtain ⟨j,hj,hjm,f,_⟩ := dual_to_fixed hh hit
    exact ⟨j,r,hj,hjm,f⟩
  · have hit : FactorAt M w h := ⟨hdiv,_,eq⟩
    have hh := hn.trans_le hnH
    obtain ⟨r,hr⟩ := hit.1
    rw [mul_comm] at hr
    obtain ⟨j,hj,hjm,f,_⟩ := dual_to_fixed hh ((factor_iff_dual hh hr).mp hit)
    exact ⟨j,r,hj,hjm,f⟩

theorem shortII_iff_threeRows (hp : (4*M+1).Prime) (hn : 0 < n)
    (hcut : (M+m+n)*(W+1) + n^2 < 4*n*m*(W+1)) :
    ShortII M ↔ ThreeRows M m n W := by
  rw [← fixed_iff_shortII hp]
  constructor
  · rintro ⟨j,r,hj,hjm,hit⟩
    obtain ⟨h,c⟩ := fixed_to_cert hp hj hjm hit
    have hh := c.factor
    have dual := (dual_iff_cert hh).mpr ⟨j,c⟩
    by_cases hj' : j < m
    · exact .inl ⟨j,r,hj,hj',hjm,hit⟩
    by_cases hh' : h < n
    · exact .inr (.inl ⟨h,r,hh,hh',dual⟩)
    obtain ⟨k,hk,prod,eq⟩ := c.complete
    by_cases hk' : k < n
    · have hx : ¬ (4*M+1) ∣ M+j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      obtain ⟨t,ck⟩ := (characterize hp hx hj hk).mp
        ⟨h,hh,by unfold Eqn at eq ⊢; linarith only [eq]⟩
      exact .inr (.inl ⟨k,t,hk,hk',(dual_iff_cert hk).mpr ⟨j,ck⟩⟩)
    obtain ⟨w,hr⟩ := c.divides
    obtain ⟨pr,su⟩ := paired c hr prod
    have hw := remaining_bound hn (le_of_not_gt hj') (le_of_not_gt hh') (le_of_not_gt hk') pr su
    have hw' := Nat.pos_of_mul_pos_left (show 0 < r*w by rw [← hr]; positivity)
    obtain ⟨a,b,pair⟩ := ordered_pair hn (le_of_not_gt hj') (le_of_not_gt hh')
      (le_of_not_gt hk') (show w ∣ h^2 from ⟨r,by rw [hr,mul_comm]⟩) pr su
    exact .inr (.inr ⟨w,a,b,hw',small_w hcut hw,pair⟩)
  · exact fun hits => (fixed_iff_shortII hp).mpr (hits.shortII hp hn)

/-- Both hard examples in research/Remaining.md have very early factor hits.
At p = 7257721 the smaller factor is composite. -/
theorem early_factors : PairAt 1814430 15 15 2 28 130770 ∧
    PairAt 2200842 27 27 4 48 184364 := by
  unfold PairAt
  decide

end ESC.TwoShift
