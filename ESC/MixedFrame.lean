module

public import ESC.HalfPivot

@[expose] public section

/-! At a composite offset, the inverse can take independent signs on its prime powers. -/
namespace ESC.MixedFrame

variable {p s a b d L A m c z : ℕ}

/-- The arithmetic data of an auxiliary vector, allowing a square root of one. -/
def At (p L : ℕ) : Prop :=
  ∃ s a b d A : ℕ, 0 < s ∧ p+s=4*A*a*d ∧ d+b^2=L*s ∧
    (2*a*b)^2 ≡ 1 [MOD s]

theorem root_iff (sum : d+b^2=L*s) :
    (2*a*b)^2 ≡ 1 [MOD s] ↔ s ∣ 4*a^2*d+1 := by
  have h : s ∣ 4*a^2*d+(2*a*b)^2 := ⟨4*a^2*L,by linear_combination 4*a^2*sum⟩
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun he => (he.symm.add_left _).trans (Nat.modEq_zero_iff_dvd.mpr h),
    fun he => Nat.ModEq.add_left_cancel' (4*a^2*d)
      ((Nat.modEq_zero_iff_dvd.mpr h).trans he.symm)⟩

theorem solve (hp : 0 < p) (hit : At p L) : Sol p := by
  obtain ⟨s,a,b,d,A,hs,row,sum,root⟩ := hit
  have eq : p+s=4*(A*a*d) := by rw [row];ring
  have hx : 0 < A*a*d := by omega
  have h := dvd_mul_of_dvd_right ((root_iff sum).mp root) A
  rw [show A*(4*a^2*d+1)=A+p*a+s*a by linear_combination 0*row - a*row] at h
  have ht := (Nat.dvd_add_left (Nat.dvd_mul_right s a)).mp h
  have prod : p*(A*a*d)=A*(p*a)*d := by ring
  exact ⟨_,_,_,hx,RatioTransfer.read hp hx eq prod ht⟩

/-- Produces a bounded representative of the root, even for a large common factor. -/
theorem of_tight (hit : TightI p) : ∃ L : ℕ, At p L := by
  obtain ⟨A,a,s,v,d,e,_,_,hs,_,_,_,row,_,prod,_⟩ := hit
  have h : s ∣ d+(2*a*d)^2 := ⟨e*d,by linear_combination 0*prod - d*prod⟩
  let b := (2*a*d)%s
  have hb : b ≡ 2*a*d [MOD s] := by simp [Nat.ModEq,b]
  have hv := Nat.modEq_zero_iff_dvd.mp
    (((hb.pow 2).add_left d).trans (Nat.modEq_zero_iff_dvd.mpr h))
  obtain ⟨L,hL⟩ := hv
  rw [mul_comm s] at hL
  exact ⟨L,s,a,b,d,A,hs,by omega,hL,(root_iff hL).mpr ⟨e,prod.symm⟩⟩

/-- With both short constructions removed, only the larger auxiliary lengths remain. -/
theorem conjecture_iff : Conjecture ↔
    ∀ p : ℕ, p.Prime → ThirdResidual p → ¬ QuickII (p/4) →
      (∀ s X : ℕ, 0 < s → p+s=4*X → ¬ HalfPivot.Pair s X) →
      (∀ L : ℕ, L ≤ 3 → ¬ At p L) → ∃ L : ℕ, 3 < L ∧ At p L := by
  constructor
  · intro h p hp hr hn _ hsmall
    obtain ⟨L,hL⟩ := of_tight (conjecture_iff_remaining.mp h p hp hr hn)
    exact ⟨L,lt_of_not_ge (fun hle => hsmall L hle hL),hL⟩
  · intro h
    rw [conjecture_iff_residual]
    intro p hp hr
    by_cases hn : QuickII (p/4)
    · have hm := hr.1.1
      simp [Mordell] at hm
      have he : 4*(p/4)+1=p := by omega
      have sol := (quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)).mpr
        (Or.inl hn)
      rwa [he] at sol
    by_contra miss
    obtain ⟨L,_,hit⟩ := h p hp hr hn
      (fun _ _ hs row hit => miss (HalfPivot.route hp.pos hs row hit).2)
      (fun _ _ hit => miss (solve hp.pos hit))
    exact miss (solve hp.pos hit)

theorem at_87481 : Sol 87481 :=
  solve (L:=1) (by decide) ⟨75,53,4,59,7,by decide,by decide,by decide,by decide⟩

/-- A product split into opposite inverse residues must have a large cofactor. -/
theorem split_cost {D R e : ℕ} (hs : 0 < s) (hr : 0 < R)
    (prod : 4*(D*R)+1=s*e) (neg : s ∣ 2*D+1) (pos : 2*R ≡ 1 [MOD s]) :
    s ≤ e := by
  have h₁ := Nat.le_of_dvd (show 0 < 2*D+1 by omega) neg
  have h₂ := Nat.le_of_dvd (show 0 < 2*R-1 by omega)
    ((Nat.modEq_iff_dvd' (show 1 ≤ 2*R by omega)).mp pos.symm)
  apply Nat.le_of_mul_le_mul_left _ hs
  rw [←prod]
  nlinarith [Nat.mul_le_mul (show s-1 ≤ 2*D by omega) (show s+1 ≤ 2*R by omega),
    Nat.sub_add_cancel hs]

/-- The least absolute representative of the ordinary inverse is 2mb². -/
theorem inverse_cost (hm : 2 ≤ m) (hb : 2 ≤ b) (hs : s+1=4*m^2*b^2) (hd : d+b^2=s)
    (hz : 2*m*z ≡ 1 [MOD s] ∨ s ∣ 2*m*z+1) (sum : d+z^2=L*s) :
    b^2+1 ≤ L := by
  let c := 2*m*b^2
  have hc : 2*m*c=s+1 := by rw [hs];unfold c;ring
  have hc₀ : 0 < c := by unfold c;positivity
  have hn : 2*c ≤ s := by nlinarith [Nat.mul_le_mul_right c (show 4 ≤ 2*m by omega)]
  have hz' : c ≤ z := by
    by_contra! h
    rcases hz with hz|hz
    · have he : z ≡ c [MOD s] := by
        have hv := hz.mul_left c
        rw [show c*(2*m*z)=s*z+z by linear_combination z*hc,mul_one] at hv
        simpa [Nat.ModEq] using hv
      have := he.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · have hv := dvd_mul_of_dvd_left hz c
      rw [show (2*m*z+1)*c=s*z+(z+c) by linear_combination z*hc] at hv
      have := Nat.le_of_dvd (show 0 < z+c by omega)
        ((Nat.dvd_add_right (Nat.dvd_mul_right _ _)).mp hv)
      omega
  have he : d+c^2=(b^2+1)*s := by
    unfold c
    linear_combination hd - b^2*hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s by omega)
  rw [←sum,←he]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left hz' 2) _

/-- For every m ≥ 2 there are arbitrarily large primes 1 modulo m with a
norm-one construction. With s,a,d fixed, all ordinary signed inverses cost
at least b²+1, and the same product admits no half-pivot split. The chosen
offset index is outside the divisors of every power of p−1. -/
theorem separation (hm : 2 ≤ m) (N : ℕ) :
    let b := 4*m+1
    ∃ p s d A : ℕ, N < p ∧ p.Prime ∧ p ≡ 1 [MOD m] ∧
      s+1=4*m^2*b^2 ∧ d+b^2=s ∧ p+s=4*A*m*d ∧
      At p 1 ∧ Sol p ∧ (∀ k : ℕ, ¬ b ∣ (p-1)^k) ∧
      (∀ z L : ℕ, (2*m*z ≡ 1 [MOD s] ∨ s ∣ 2*m*z+1) → d+z^2=L*s → b^2+1 ≤ L) ∧
      ¬ ∃ D R : ℕ, D*R=m^2*d ∧ s ∣ 2*D+1 ∧ 2*R ≡ 1 [MOD s] := by
  intro b
  have hb : 2 ≤ b := by unfold b;omega
  have h₂ : 4 ≤ m^2 := by nlinarith
  have h₄ : 4*b^2 ≤ m^2*b^2 := Nat.mul_le_mul_right _ h₂
  have h₅ : 4*m^2 ≤ m^2*b^2 := by
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 4*m^2*b^2 by rw [mul_assoc];omega)
  have hs' : s+1=4*m^2*b^2 := by omega
  rw [mul_assoc] at hs
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b^2 ≤ s by omega)
  have hd' : d+b^2=s := by omega
  have hs₀ : 0 < s := by omega
  have hd₀ : 0 < d := by omega
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 4*m^2 by omega)
  have hprod : 4*(m^2*d)+1=s*e := by
    linear_combination 4*m^2*hd' + hs' + s*he
  let Q := 4*m*d
  have hQ : 0 < Q := by unfold Q; positivity
  have hc : s.Coprime Q := by
    apply Nat.coprime_of_dvd
    intro q hq hqs hqd
    have hq' : q ∣ 4*(m^2*d) := by
      rw [show 4*(m^2*d)=Q*m by unfold Q; ring]
      exact dvd_mul_of_dvd_left hqd _
    exact hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hq').mp
      (hprod.symm ▸ dvd_mul_of_dvd_left hqs e)))
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show s ≤ Q by
    unfold Q; nlinarith [Nat.mul_le_mul_right d (show 8 ≤ 4*m by omega)])
  have hrc : r.Coprime Q := by
    rw [hr] at hc ⊢
    simpa [Nat.coprime_add_self_right, Nat.coprime_self_add_right,Nat.coprime_comm] using hc
  have hmod : r ≡ 2 [MOD b] := by
    apply Nat.ModEq.add_left_cancel' (s+d)
    have h₁ : b ∣ s+d+r := ⟨d,by unfold Q at hr;unfold b;linear_combination 0*hr - hr⟩
    have h₃ : b ∣ s+d+2 := by
      apply (Nat.dvd_add_left (dvd_mul_right b b)).mp
      exact ⟨8*m^2*b,by linear_combination hd' + 2*hs'⟩
    exact (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₃).symm
  have hrb : r.Coprime b := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,show r % b = 2 % b from hmod,←Nat.gcd_rec]
    change b.Coprime 2
    rw [Nat.coprime_two_right]
    exact ⟨2*m,by unfold b;ring⟩
  obtain ⟨p,hN,hp,hh⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (show Q*b ≠ 0 by positivity) (hrc.mul_right hrb)
  have hpr := hh.of_dvd (dvd_mul_right Q b)
  have skip (k : ℕ) : ¬ b ∣ (p-1)^k := by
    have h₁ : p-1 ≡ 1 [MOD b] := by
      apply Nat.ModEq.add_left_cancel' 1
      rw [show 1+(p-1)=p by have := hp.pos;omega]
      exact (hh.of_dvd (dvd_mul_left b Q)).trans hmod
    have h := h₁.pow k
    rw [one_pow] at h
    intro hdv
    have := Nat.dvd_one.mp ((h.dvd_iff (dvd_refl _)).mp hdv)
    omega
  have hrow := hpr.add_left s
  rw [←hr] at hrow
  obtain ⟨A,hA⟩ := (hrow.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have row : p+s=4*A*m*d := by unfold Q at hA;linear_combination hA
  have hpm : p ≡ 1 [MOD m] := by
    apply Nat.ModEq.add_left_cancel' s
    have hdv : m ∣ s+1 := ⟨4*m*b^2, by rw [hs'];ring⟩
    exact (Nat.modEq_zero_iff_dvd.mpr (show m ∣ s+p from
      ⟨4*A*d,by linear_combination row⟩)).trans (Nat.modEq_zero_iff_dvd.mpr hdv).symm
  have hit : At p 1 := by
    refine ⟨s,m,b,d,A,hs₀,row,by omega,?_⟩
    rw [show (2*m*b)^2=s+1 by rw [hs'];ring]
    simp [Nat.ModEq]
  refine ⟨p,s,d,A,hN,hp,hpm,hs',hd',row,hit,solve hp.pos hit,skip,
    fun _ _ => inverse_cost hm hb hs' hd',?_⟩
  rintro ⟨D,R,hDR,hneg,hpos⟩
  have hR := Nat.pos_of_mul_pos_left (show 0 < D*R by rw [hDR];positivity)
  rw [←hDR] at hprod
  have := split_cost hs₀ hR hprod hneg hpos
  omega

/-- A mixed witness with b² dividing A a L² already falls in the Type II branch. -/
theorem redundant {M : ℕ} (hp : (4*M+1).Prime) (hm : M%3=0)
    (hb : 0 < b) (hL : 0 < L) (row : 4*M+1+s=4*A*a*d)
    (sum : d+b^2=L*s) (hd : b^2 ∣ A*a*L^2) : QuickII M := by
  have hQ : 0 < 4*A*a := Nat.pos_of_mul_pos_right (show 0 < 4*A*a*d by omega)
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (Nat.mul_pos hQ hL)
  have qeq : 4*A*a*L = 1+q := hq
  have qprod : (4*M+1)*L+b^2=q*d := by
    linear_combination L*row + sum + d*qeq
  obtain ⟨g,u,w,hg,hc,hu,hw⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (b^2) hL)
  have hu' := Nat.pos_of_mul_pos_right (show 0 < u*g by rw [←hu];positivity)
  have hw' := Nat.pos_of_mul_pos_right (show 0 < w*g by omega)
  have hdiv : u ∣ A*a*g := by
    apply (hc.pow_right 2).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right hg
    rwa [←hu,show w^2*(A*a*g)*g=A*a*L^2 by rw [hw];ring]
  obtain ⟨k,hk⟩ := hdiv
  have hco : q.Coprime g := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_left (Nat.gcd_dvd_left q g)).mp
    rw [←qeq]
    exact (Nat.gcd_dvd_right q g).trans (dvd_mul_of_dvd_right
      ⟨w,hw.trans (mul_comm ..)⟩ _)
  have hdiv' : q ∣ w*(4*M+1)+u := by
    apply hco.dvd_of_dvd_mul_right
    exact ⟨d,by rw [← qprod,hu,hw];ring⟩
  obtain ⟨v,hv⟩ := hdiv'
  apply quick_of_linear (d:=k) hp hm hu' hw' hv
  calc
    q+1 = 4*A*a*L := by omega
    _ = 4*u*w*k := by rw [hw];linear_combination 4*w*hk

theorem at_225289 : Sol 225289 :=
  solve (L:=3) (by decide) ⟨375,2,31,164,172,by decide,by decide,by decide,by decide⟩

end ESC.MixedFrame
