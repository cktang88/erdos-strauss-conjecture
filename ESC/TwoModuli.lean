module

public import ESC.ElevenRescue

@[expose] public section

/-! Opposite dual residues may use different cofactors. Even a single
orientation imposes a size and divisor restriction on the norm prime. -/
namespace ESC.TwoModuli

variable {p ℓ m n h k r s a b d X B M : ℕ}

theorem gcd_dvd (he : 4*h=m*ℓ+1) (hf : 4*k=n*ℓ+1) :
    (h.gcd k : ℤ) ∣ (m:ℤ)-n := by
  have eq : (m:ℤ)-n = 4*(m:ℤ)*k - 4*(n:ℤ)*h := by
    have e : 4*(h:ℤ)=m*(ℓ:ℤ)+1 := by exact_mod_cast he
    have f : 4*(k:ℤ)=n*(ℓ:ℤ)+1 := by exact_mod_cast hf
    linarith only [congrArg (· * (n:ℤ)) e, congrArg (· * (m:ℤ)) f]
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)

private theorem rescue (hp : p.Prime) (hc : p%12=1)
    (he : 4*h=m*ℓ+1) (hr : r ∣ h^2) (hd : m*ℓ ∣ p+4*r) : QuickII (p/4) := by
  have eq : 4*(p/4)+1 = p := by omega
  have hp' : (4*(p/4)+1).Prime := by rwa [eq]
  have hit : Transfer.DualAt (p/4) h r :=
    ⟨hr, by rw [eq,he,Nat.add_sub_cancel];exact hd⟩
  obtain ⟨i,hi,hb,hf,_⟩ := Transfer.dual_to_fixed (by omega : 0 < h) hit
  exact (Transfer.residual_shortII_iff hp' (by omega)).mp
    ((Transfer.fixed_iff_shortII hp').mp ⟨i,r,hi,hb,hf⟩)

/-- Different cofactors, with both auxiliary congruences at the same p. -/
theorem lift_pair (hp : p.Prime) (hc : p%12=1)
    (hl : ℓ.Prime) (hn : ℓ ∣ p^2+44) (hm : m.Coprime ℓ) (hn' : n.Coprime ℓ)
    (he : 4*h=m*ℓ+1) (hf : 4*k=n*ℓ+1) (hr : r ∣ h^2) (hs : s ∣ k^2)
    (ha : ℓ ∣ r+s) (hb : 16*r*s ≡ 44 [MOD ℓ])
    (h₁ : m ∣ p+4*r) (h₂ : n ∣ p+4*s) : QuickII (p/4) := by
  have hz : 4*p*(r+s) ≡ 0 [MOD ℓ] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ha _)
  have hd : ℓ ∣ (p+4*r)*(p+4*s) := by
    rw [show (p+4*r)*(p+4*s) = p^2 + (4*p*(r+s)+16*r*s) by ring]
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((hz.add hb).add_left _).trans (by
      rw [zero_add]
      exact Nat.modEq_zero_iff_dvd.mpr hn)
  rcases hl.dvd_mul.mp hd with h'|h'
  · exact rescue hp hc he hr (hm.mul_dvd_of_dvd_of_dvd h₁ h')
  · exact rescue hp hc hf hs (hn'.mul_dvd_of_dvd_of_dvd h₂ h')

private theorem split (hh : 0 < h) (hr : r ∣ h^2) :
    ∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ h=a*b*d ∧ r=a^2*d := by
  have hrp := Nat.pos_of_dvd_of_pos hr (pow_pos hh 2)
  obtain ⟨g,a,b,hg,hab,hr',hh'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left h hrp)
  have ha := Nat.pos_of_mul_pos_right (hr' ▸ hrp : 0 < a*g)
  have hb := Nat.pos_of_mul_pos_right (hh' ▸ hh : 0 < b*g)
  have hh'' : a*g ∣ (b*b*g)*g := by
    rw [← hr', show b*b*g*g = (b*g)^2 by ring, ← hh']
    exact hr
  obtain ⟨d,hd⟩ := (hab.mul_right hab).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_right hg hh'')
  exact ⟨a,b,d,ha,hb,Nat.pos_of_mul_pos_left (hd ▸ hg : 0 < a*d),
    by rw [hh',hd];ring,by rw [hr',hd];ring⟩

private theorem size (hl : 0 < ℓ) (he : 4*h=m*ℓ+1) (hh : h=a*b*d)
    (hs : ℓ ≤ 45*b^2) : 16*(a*d)^2 ≤ 45*(m+1)^2*ℓ := by
  apply Nat.le_of_mul_le_mul_right _ hl
  calc
    _ ≤ 16*(a*d)^2*(45*b^2) := Nat.mul_le_mul_left _ hs
    _ = 45*(4*h)^2 := by rw [hh]; ring
    _ ≤ 45*((m+1)*ℓ)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [he,add_mul];omega) 2)
    _ = _ := by ring

/-- The smaller reduced coordinate and the common factor determine two
possible integers divisible by ℓ. Neither integer depends on m. -/
theorem encode (hl : 0 < ℓ) (he : 4*h=m*ℓ+1) (hr : r ∣ h^2)
    (ht : ℓ ∣ (4*r)^2+44) :
    ∃ i d : ℕ, 0 < i ∧ 0 < d ∧ 16*(i*d)^2 ≤ 45*(m+1)^2*ℓ ∧
      (ℓ ∣ 16*i^4*d^2+44 ∨ ℓ ∣ 704*i^4*d^2+1) := by
  obtain ⟨a,b,d,ha,hb,hd,hh,hr'⟩ := split (by omega) hr
  have ho : 4*h ≡ 1 [MOD ℓ] := by rw [he];simp [Nat.ModEq]
  have hn : ℓ ∣ a^2+44*b^2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      _ = (1:ℕ)^2*a^2+44*b^2 := by simp
      _ ≡ (4*h)^2*a^2+44*b^2 [MOD ℓ] := ((ho.symm.pow 2).mul_right _).add_right _
      _ = ((4*r)^2+44)*b^2 := by rw [hh,hr'];ring
      _ ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ht _)
  have hs := Nat.le_of_dvd (by positivity : 0 < a^2+44*b^2) hn
  rcases le_total a b with hab|hab
  · refine ⟨a,d,ha,hd,size hl he hh ?_,.inl ?_⟩
    · linarith only [hs,Nat.pow_le_pow_left hab 2]
    · rw [hr'] at ht
      convert ht using 1
      ring
  refine ⟨b,d,hb,hd,size hl he (by rw [hh,mul_comm a]) ?_,.inr ?_⟩
  · linarith only [hs,Nat.pow_le_pow_left hab 2]
  apply Nat.modEq_zero_iff_dvd.mp
  calc
    _ = 704*b^4*d^2+1^2 := by simp
    _ ≡ 704*b^4*d^2+(4*h)^2 [MOD ℓ] := (ho.symm.pow 2).add_left _
    _ = (a^2+44*b^2)*(4*b*d)^2 := by rw [hh];ring
    _ ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hn _)

private def large (X n : ℕ) := n.primeFactors.filter (X ≤ ·)

private theorem large_card (hx : 0 < X) (hn : 0 < n) (hu : n < X^5) :
    (large X n).card ≤ 4 := by
  by_contra! hc
  apply hu.not_ge
  calc
    X^5 ≤ X^(large X n).card := Nat.pow_le_pow_right hx hc
    _ = ∏ _ ∈ large X n, X := (Finset.prod_const _).symm
    _ ≤ ∏ q ∈ large X n, q :=
      Finset.prod_le_prod fun _ h => (Finset.mem_filter.mp h).2
    _ ≤ n := Nat.le_of_dvd hn
      ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _))

/-- A finite count for the union over *all* cofactors up to M.
The sum is at most 8B times the B-th harmonic number. -/
theorem count (S : Finset ℕ) (hx : 0 < X)
    (hb : 45*(M+1)^2*(2*X) ≤ 16*B^2) (hu : 704*B^4+44 < X^5)
    (hits : ∀ ℓ ∈ S, ℓ.Prime ∧ X ≤ ℓ ∧ ℓ ≤ 2*X ∧
      ∃ m h r : ℕ, m ≤ M ∧ 4*h=m*ℓ+1 ∧ r ∣ h^2 ∧ ℓ ∣ (4*r)^2+44) :
    S.card ≤ ∑ i ∈ Finset.Icc 1 B, B/i*8 := by
  let F (i d : ℕ) := large X (16*i^4*d^2+44) ∪ large X (704*i^4*d^2+1)
  let G (i : ℕ) := (Finset.Icc 1 (B/i)).biUnion (F i)
  have hsub : S ⊆ (Finset.Icc 1 B).biUnion G := by
    intro ℓ hl
    obtain ⟨hp,hlo,hhi,m,h,r,hm,he,hr,ht⟩ := hits ℓ hl
    obtain ⟨i,d,hi,hd,hs,hf⟩ := encode hp.pos he hr ht
    have hprod : i*d ≤ B := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
      exact hs.trans ((Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hm) 2)) hhi).trans hb)
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_Icc.mpr
      ⟨hi,(Nat.le_mul_of_pos_right _ hd).trans hprod⟩,Finset.mem_biUnion.mpr
      ⟨d,Finset.mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm])⟩,?_⟩⟩
    apply Finset.mem_union.mpr
    rcases hf with H|H
    · exact .inl (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp,H,by positivity⟩,hlo⟩)
    · exact .inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp,H,by positivity⟩,hlo⟩)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro i hi
  have hip := (Finset.mem_Icc.mp hi).1
  have h8 : ∀ d ∈ Finset.Icc 1 (B/i), (F i d).card ≤ 8 := by
    intro d hd
    obtain ⟨hdp,hdb⟩ := Finset.mem_Icc.mp hd
    have hb' : i*d ≤ B := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hip).mp hdb
    have hh : i^4*d^2 ≤ B^4 := calc
      _ ≤ i^4*d^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hdp (by decide))
      _ = (i*d)^4 := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left hb' 4
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      (large_card hx (by positivity) ?_) (large_card hx (by positivity) ?_)) <;>
      linarith only [hu,hh,Nat.zero_le (i^4*d^2)]
  simpa [Nat.card_Icc,G] using
    Finset.card_biUnion_le_card_mul (Finset.Icc 1 (B/i)) (F i) 8 h8

end ESC.TwoModuli
