module

public import ESC.Exchange

@[expose] public section

/-! The least auxiliary target of a fixed Type I divisor, independent of the label. -/

namespace ESC.Exchange

variable {M j k ρ σ N L A n D w u v : ℕ}

/-- The divisor test for a label `4*j-1` at `4*M+1`. We impose `1 ≤ j ≤ M` separately. -/
def Marked (M j ρ : ℕ) : Prop :=
  ρ ∣ (M+j)^2 ∧ 4*j-1 ∣ j+ρ

/-- Record the label, its divisor, and the auxiliary target of an exchange. -/
def ViaAt (M j ρ N : ℕ) : Prop :=
  ∃ L A n D w u v, Route (4*M+1) L A n D w u v ∧
    j = n*D*u ∧ ρ = n*D*n*N ∧ N = L*A

/-- The least auxiliary target if the divisor occurs at any allowed label. -/
def leastTarget (M ρ : ℕ) := ρ / ρ.gcd (M^2)

theorem leastTarget_eq (hd : ρ ∣ (M+j)^2) :
    leastTarget M ρ = ρ / ρ.gcd ((M.gcd j)^2) := by
  unfold leastTarget
  rw [← Nat.gcd_add_self_right M j, add_comm j M, ← Nat.pow_gcd_pow,
    Nat.gcd_comm (M^2), ← Nat.gcd_assoc, Nat.gcd_eq_left hd]

theorem leastTarget_dvd_iff (hr : 0 < ρ) :
    leastTarget M ρ ∣ N ↔ ρ ∣ M^2*N := by
  obtain ⟨g,a,b,hg,hab,hρ,hM⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (M^2) hr)
  unfold leastTarget
  rw [hρ,hM,Nat.gcd_mul_right,hab.gcd_eq_one,one_mul,Nat.mul_div_cancel _ hg,
    mul_right_comm b]
  exact ⟨fun h => Nat.mul_dvd_mul (h.trans (Nat.dvd_mul_left N b)) (dvd_refl _),
    fun h => hab.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg h)⟩

/-- Relative to the same input, even changing labels while multiplying the
divisor can only increase the minimum in the divisibility order. -/
theorem leastTarget_mono (hd : ρ ∣ σ) (hs : 0 < σ) :
    leastTarget M ρ ∣ leastTarget M σ := by
  rw [leastTarget_dvd_iff (Nat.pos_of_dvd_of_pos hd hs)]
  exact hd.trans ((leastTarget_dvd_iff hs).mp (dvd_refl _))

theorem ViaAt.spec (h : ViaAt M j ρ N) :
    Marked M j ρ ∧ leastTarget M ρ ∣ N := by
  obtain ⟨L,A,n,D,w,u,v,r,hj,hr,hN⟩ := h
  have hn := r.first
  have hD := r.coeff
  have hu := r.left
  have hl := r.level
  have ha := r.scale
  have hm : M=n*D*w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    linear_combination r.input
  have hρ : 0 < ρ := by rw [hr,hN]; positivity
  refine ⟨⟨?_,?_⟩,(leastTarget_dvd_iff hρ).mpr ?_⟩
  · obtain ⟨b,hb⟩ := r.factor
    obtain ⟨z,hz⟩ := r.mark
    refine ⟨D*b*z^2,?_⟩
    rw [hm,hj,← mul_add,hz,hr,hN,hb]
    ring
  · refine ⟨n*D*v,?_⟩
    have hs : 4*j-1+1=4*j := Nat.sub_add_cancel (by have : 0 < j := by rw [hj]; positivity
                                                    omega)
    rw [hr,hN,hj]
    rw [hj] at hs
    linear_combination (n*D*v)*hs.symm - (n*D)*r.row
  · refine ⟨D*w^2,?_⟩
    rw [hr,hm]
    ring

private theorem splitSquare {N Y : ℕ} (hp : 0 < N) (hd : N ∣ Y^2) :
    ∃ L A, 0 < L ∧ 0 < A ∧ A ∣ L ∧ L ∣ Y ∧ N = L*A := by
  obtain ⟨L,A,b,hL,hab,hN,hY⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left Y hp)
  refine ⟨L,A,hL,Nat.pos_of_mul_pos_right (show 0 < A*L by rwa [← hN]),
    (hab.pow_right 2).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hL ?_),
    ⟨b,by rw [hY,mul_comm]⟩,by rw [hN,mul_comm]⟩
  rwa [← hN,show b^2*L*L=Y^2 by rw [hY];ring]

/-- Remove the two common factors with gcd operations, including all prime powers.
The remaining target divides the squared row and is coprime to the reduced input. -/
private theorem normalizeSquare (hj : 0 < j) (hd : ρ ∣ (M+j)^2) :
    ∃ n D w u N, 0 < n ∧ 0 < D ∧ 0 < u ∧ 0 < N ∧ M=n*D*w ∧ j=n*D*u ∧
      ρ=n*D*n*N ∧ N ∣ (w+u)^2 ∧ N.Coprime w ∧ leastTarget M ρ=N := by
  have hr := Nat.pos_of_dvd_of_pos hd (by positivity)
  obtain ⟨c,r,y,hc,hry,hrc,hg⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (M.gcd j) hr)
  obtain ⟨n,N,D,hn,hND,hrn,hcn⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right r hc)
  have hD := Nat.pos_of_mul_pos_right (show 0 < D*n by rwa [← hcn])
  have hrp := Nat.pos_of_mul_pos_right (show 0 < r*c by rwa [← hrc])
  have hN := Nat.pos_of_mul_pos_right (show 0 < N*n by rwa [← hrn])
  have hNy : N.Coprime y := Nat.Coprime.of_dvd_left ⟨n,hrn⟩ hry
  have hcg : c ∣ M.gcd j := ⟨y, by rw [hg,mul_comm]⟩
  obtain ⟨w,hw⟩ := hcg.trans (Nat.gcd_dvd_left M j)
  obtain ⟨u,hu⟩ := hcg.trans (Nat.gcd_dvd_right M j)
  have hy : w.gcd u = y := by
    apply Nat.eq_of_mul_eq_mul_right hc
    rw [← Nat.gcd_mul_right, mul_comm w c, mul_comm u c, ← hw, ← hu, hg]
  have hr' : ρ=N*(n*c) := by rw [hrc,hrn]; ring
  have hd' : N ∣ (w+u)^2 := by
    apply hND.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < n*c by positivity)
    rwa [← hr',show D*(w+u)^2*(n*c)=(M+j)^2 by rw [hw,hu,hcn];ring]
  have hcop : N.Coprime w := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    rw [← (hNy.pow_right 2).gcd_eq_one,← hy,← Nat.gcd_add_self_right w u,
      add_comm u w,← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      (Nat.dvd_gcd ((Nat.gcd_dvd_right N w).trans (dvd_pow_self _ (by decide)))
        ((Nat.gcd_dvd_left N w).trans hd'))
  refine ⟨n,D,w,u,N,hn,hD,Nat.pos_of_mul_pos_left (show 0 < c*u by rwa [← hu]),
    hN,by rw [hw,hcn];ring,by rw [hu,hcn];ring,by rw [hr',hcn];ring,hd',hcop,?_⟩
  rw [leastTarget_eq hd,hr',hg,show (y*c)^2 = D*y^2*(n*c) by rw [hcn]; ring,
    Nat.gcd_mul_right,(hND.mul_right (hNy.pow_right 2)).gcd_eq_one, one_mul,
    Nat.mul_div_cancel _ (by positivity)]

theorem Marked.attain (h : Marked M j ρ) (hj : 0 < j) (hjM : j ≤ M) :
    ViaAt M j ρ (leastTarget M ρ) := by
  obtain ⟨n,D,w,u,N,hn,hD,hu,hN,hm,hj',hr,hd,hcop,ht⟩ := normalizeSquare hj h.1
  obtain ⟨L,A,hL,hA,hf,hL',he⟩ := splitSquare hN hd
  have hc : (4*j-1).Coprime (n*D) :=
    Nat.Coprime.of_dvd_right (show n*D ∣ 4*j from ⟨4*u,by rw [hj'];ring⟩)
      ((Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _))
  have hh : 4*j-1 ∣ u+n*N := hc.dvd_of_dvd_mul_left (by
    rw [show n*D*(u+n*N)=j+ρ by rw [hr,hj']; ring]
    exact h.2)
  obtain ⟨v,hv⟩ := hh
  have hv' := Nat.pos_of_mul_pos_left (show 0 < (4*j-1)*v by rw [← hv]; positivity)
  refine ⟨L,A,n,D,w,u,v,⟨hL,hA,hf,hn,hD,hu,hv',?_,
    Nat.Coprime.of_dvd_left ⟨A,he⟩ hcop,?_,hL',?_⟩,hj',by rw [ht,hr],ht.trans he⟩
  · rw [hm]
    ring
  · have hs : 4*j-1+1=4*j := Nat.sub_add_cancel (by omega)
    rw [he] at hv
    rw [hj'] at hs hv
    linear_combination v*hs.symm - hv
  · rw [show 4*n*D*u=4*j by rw [hj']; ring]
    omega

/-- The fixed divisor test is exact and gives a minimum in the divisibility order. -/
theorem marked_iff_minimum (hj : 0 < j) (hjM : j ≤ M) :
    Marked M j ρ ↔ ViaAt M j ρ (leastTarget M ρ) ∧
      ∀ N, ViaAt M j ρ N → leastTarget M ρ ∣ N :=
  ⟨fun h => ⟨h.attain hj hjM,fun _ H => H.spec.2⟩,fun h => h.1.spec.1⟩

theorem Marked.product (h : Marked M j ρ) (hj : 0 < j) :
    4*j-1 ∣ 4*ρ+1 := by
  apply (Nat.dvd_add_right (dvd_refl (4*j-1))).mp
  rw [show 4*j-1+(4*ρ+1)=4*(j+ρ) by omega]
  exact dvd_mul_of_dvd_right h.2 _

/-- This part does not require a mark at either label. -/
theorem shared_square (hj : ρ ∣ (M+j)^2) (hk : ρ ∣ (M+k)^2) :
    ρ ∣ (k-j)^2 := by
  have h := Nat.dvd_gcd hj hk
  rw [Nat.pow_gcd_pow] at h
  apply h.trans
  apply pow_dvd_pow_of_dvd
  rw [show k-j=M+k-(M+j) by omega]
  exact Nat.dvd_sub (Nat.gcd_dvd_right (M+j) (M+k)) (Nat.gcd_dvd_left (M+j) (M+k))

/-- A divisor borrowed from a nearby row would automatically yield descent
if it is marked at the new row. -/
theorem Marked.borrow (h : Marked M k ρ) (hk : 0 < k) (hkM : k ≤ M)
    (hj : j < k) (hd : ρ ∣ (M+j)^2) :
    ViaAt M k ρ (leastTarget M ρ) ∧ leastTarget M ρ ∣ (k-j)^2 ∧
      3*k-1 ≤ ρ ∧ ρ ≤ (k-j)^2 := by
  have hδ : 0 < k-j := by omega
  have hr := Nat.pos_of_dvd_of_pos h.1 (by positivity)
  have hδ' := shared_square hd h.1
  refine ⟨h.attain hk hkM,(leastTarget_dvd_iff hr).mpr (dvd_mul_of_dvd_right hδ' _),
    ?_,Nat.le_of_dvd (by positivity) hδ'⟩
  have := Nat.le_of_dvd (by positivity) h.2
  omega

/-- Reusing the same marked divisor forces widely separated labels.
The gcd of the labels divides their difference in indices and is coprime to ρ. -/
theorem Marked.spacing (h : Marked M j ρ) (h' : Marked M k ρ) (hj : 0 < j)
    (hjk : j < k) : (4*j-1)*(4*k-1) ≤ 4*(k-j)^2+1 := by
  let g := (4*j-1).gcd (4*k-1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs := h.product hj
  have ht := h'.product (by omega)
  have hc : g.Coprime (4*ρ) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_right (Nat.gcd_dvd_right g (4*ρ))).mp
    exact (Nat.gcd_dvd_left g _).trans ((Nat.gcd_dvd_left _ _).trans hs)
  obtain ⟨hc4,hcr⟩ := Nat.coprime_mul_iff_right.mp hc
  have hδ : g ∣ k-j := by
    apply hc4.dvd_of_dvd_mul_left
    rw [show 4*(k-j)=(4*k-1)-(4*j-1) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  have hδ' : g^2*ρ ∣ (k-j)^2 :=
    (hcr.pow_left 2).mul_dvd_of_dvd_of_dvd (pow_dvd_pow_of_dvd hδ 2) (shared_square h.1 h'.1)
  have hr := Nat.pos_of_dvd_of_pos h.1 (by positivity)
  have h1 := Nat.le_of_dvd (show 0 < (k-j)^2 by have : 0 < k-j := by omega
                                                positivity) hδ'
  have h2 := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd hs ht)
  rw [← Nat.gcd_mul_lcm]
  refine (Nat.mul_le_mul_left g h2).trans ?_
  have h3 : 1 ≤ 4*g*ρ := by have : 0 < 4*g*ρ := by positivity
                            omega
  nlinarith [Nat.mul_le_mul_right g h3, Nat.mul_le_mul_left (4*g*ρ-1) hg]

theorem Marked.separated (h : Marked M j ρ) (h' : Marked M k ρ) (hj : 2 ≤ j)
    (hjk : j < k) : 5*j < k := by
  have h1 := h.spacing h' (by omega) hjk
  by_contra! h2
  have he : k = j+(k-j) := by omega
  have h3 : k-j ≤ 4*j := by omega
  have h4 : 4*j-1+1=4*j := by omega
  have h5 : 4*k-1+1=4*k := by omega
  have h6 : (4*j-1)*(4*k-1)+4*j+4*k=16*j*k+1 := by
    linear_combination (4*k-1)*h4 + (4*j)*h5 - h5
  nlinarith [Nat.mul_le_mul_right (k-j) h3, Nat.mul_le_mul_left j hj,
    congrArg (j*·) he]

/-- Search at another label using even an unmarked divisor on the first row.
For a fixed divisor the new modulus must come from the finite set of divisors
of `4*ρ+1`, and the remaining test only sees the gap in indices. -/
theorem transfer_iff (hj : j < k) (hd : ρ ∣ (M+j)^2) :
    Marked M k ρ ↔ ρ ∣ (k-j)^2 ∧ 4*k-1 ∣ 4*ρ+1 := by
  refine ⟨fun h => ⟨shared_square hd h.1,h.product (by omega)⟩,?_⟩
  rintro ⟨hδ,hs⟩
  constructor
  · have hg := Nat.dvd_gcd hd hδ
    rw [Nat.pow_gcd_pow] at hg
    apply hg.trans
    apply pow_dvd_pow_of_dvd
    rw [show M+k=M+j+(k-j) by omega]
    exact dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  · have hc : (4*k-1).Coprime 4 := Nat.Coprime.of_dvd_right (Nat.dvd_mul_right 4 k)
      ((Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _))
    apply hc.dvd_of_dvd_mul_left
    rw [show 4*(k+ρ)=(4*k-1)+(4*ρ+1) by omega]
    exact dvd_add (dvd_refl _) hs

/-- Retaining a divisor can never work across a gap dividing M. -/
theorem no_transfer_of_dvd (hd : ρ ∣ (M+j)^2) (hk : 0 < k) (hkM : k ≤ M)
    (hδ : k-j ∣ M) : ¬ Marked M k ρ := by
  intro h
  have he := (shared_square hd h.1).trans (pow_dvd_pow_of_dvd hδ 2)
  have hr := Nat.pos_of_dvd_of_pos h.1 (by positivity)
  have ht : leastTarget M ρ=1 := by
    rw [← Nat.dvd_one,leastTarget_dvd_iff hr,mul_one]
    exact he
  obtain ⟨L,A,n,D,w,u,v,H,_,_,hne⟩ := h.attain hk hkM
  obtain ⟨_,R,g,e,_,_,_,hs⟩ := H.auxiliary
  rw [← hne,ht,Nat.cast_one,jacobiSym.one_left] at hs
  norm_num at hs

/-- A subfactor can yield genuine descent. The first row may itself be unmarked. -/
theorem descend_of_factor (hj : j < k) (hk : k ≤ M) (hd : ρ ∣ (M+j)^2)
    (hf : σ ∣ ρ) (hδ : σ ∣ (k-j)^2) (hs : 4*k-1 ∣ 4*σ+1)
    (hb : (k-j)^2 < 4*M+1) :
    ViaAt M k σ (leastTarget M σ) ∧ leastTarget M σ ∣ leastTarget M ρ ∧
      leastTarget M σ < 4*M+1 := by
  have hm : 0 < M := by omega
  have h := (transfer_iff hj (hf.trans hd)).mpr ⟨hδ,hs⟩
  obtain ⟨r,hd',_⟩ := h.borrow (by omega) hk hj (hf.trans hd)
  exact ⟨r,leastTarget_mono hf (Nat.pos_of_dvd_of_pos hd (by positivity)),
    lt_of_le_of_lt (Nat.le_of_dvd (by have : 0 < k-j := by omega
                                      positivity) hd') hb⟩

/-- At 541 the original divisor cannot descend, but dropping a factor of 22
and increasing the index by 14 produces a smaller target. -/
theorem descent_541 :
    ViaAt 135 19 2156 2156 ∧ (∀ N, ViaAt 135 19 2156 N → 541 < N) ∧
      ViaAt 135 33 98 98 := by
  have h : Marked 135 19 2156 := by unfold Marked; decide
  obtain ⟨r,r'⟩ := (marked_iff_minimum (by decide : 0 < 19) (by decide : 19 ≤ 135)).mp h
  refine ⟨r,fun N H => ?_,(descend_of_factor (by decide : 19 < 33) (by decide) h.1
    (by decide : 98 ∣ 2156) (by decide) (by decide) (by decide)).1⟩
  have hd : 2156 ∣ N := r' N H
  obtain ⟨L,A,n,D,w,u,v,hR,_,_,e⟩ := H
  have hp := hR.level
  have ha := hR.scale
  exact lt_of_lt_of_le (by decide : 541 < 2156) (Nat.le_of_dvd (by rw [e]; positivity) hd)

end ESC.Exchange
