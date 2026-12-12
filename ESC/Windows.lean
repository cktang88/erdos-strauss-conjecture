module

public import ESC.Squarefree

@[expose] public section

/-!
# Four divisor tests with adjustable limits for Type I

An application of the small-coordinate product in Elsholtz–Tao §3.
A limit is exclusive. No enumeration of all offsets below p is required.
-/

namespace ESC

/-- Offset, complementary factor, product ud, and product ua, in that order.
All inner loops are over factors of positive integers. -/
def Windows (p S E B C : ℕ) : Prop :=
  (∃ s x r : ℕ, 0 < s ∧ s < S ∧ s < p ∧ s+p = 4*x ∧
      r ∣ x^2 ∧ s ∣ p*p+4*r) ∨
  (∃ e a v d : ℕ, 0 < e ∧ e < E ∧ 4*a*v*d = p*e+1 ∧ e ∣ a+v) ∨
  (∃ b u s : ℕ, 0 < b ∧ b < B ∧ u ∣ b ∧ 0 < s ∧ s < p ∧
      s ∣ p*p+4*b*u ∧ 4*b ∣ s+p) ∨
  (∃ c u a s : ℕ, 0 < c ∧ c < C ∧ c = u*a ∧ s ∣ a*p+u ∧ 4*c ∣ s+p)

private theorem factor_equation {p u a s v d e : ℕ} (hu : 0 < u)
    (hv : s*v = a*p+u) (hd : s+p = 4*u*a*d) (he : u*e = a+v) :
    4*a*v*d = p*e+1 := by
  apply Nat.eq_of_mul_eq_mul_left hu
  linarith only [hv,congrArg (· * v) hd,congrArg (p * ·) he]

/-- A weighted product gives independent limits for the four searches. -/
theorem TightI.windows {p S E B C : ℕ} (h : TightI p)
    (hsize : 5*p^3 ≤ 8*S*E*B^2*C) : Windows p S E B C := by
  obtain ⟨u,a,s,v,d,e,hu,ha,hs,hd,hsp,hv,hx,he,hse,_⟩ := h
  have ht : s ∣ p*p+4*(u*d)*u := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right s p)).mp
    exact ⟨4*u*d*v, by
      linarith only [congrArg (· * (4*u*d)) hv,congrArg (· * p) hx]⟩
  by_cases ls : s < S
  · exact .inl ⟨s,u*a*d,u*d*u,hs,ls,hsp,by linarith,⟨a^2*d,by ring⟩,
      by rwa [← mul_assoc]⟩
  right
  by_cases le : e < E
  · have he' := Nat.pos_of_mul_pos_left (show 0 < s*e by omega)
    exact .inl ⟨e,a,v,d,he',le,factor_equation hu hv hx he,⟨u,by rw [← he]; ring⟩⟩
  right
  by_cases lb : u*d < B
  · exact .inl ⟨u*d,u,s,by positivity,lb,Nat.dvd_mul_right _ _,hs,hsp,ht,
      ⟨a,by rw [hx]; ring⟩⟩
  right
  by_cases lc : u*a < C
  · exact ⟨u*a,u,a,s,by positivity,lc,rfl,⟨v,hv.symm⟩,⟨d,by rw [hx]; ring⟩⟩
  have hbound : 2*(u*a*d) < p := by linarith
  have h5 : s*e ≤ 5*a^2*d := by
    have := (show 0 < a^2*d by positivity)
    linarith only [hse,this]
  exfalso
  refine (not_lt_of_ge hsize) ?_
  calc
    8*S*E*B^2*C ≤ 8*s*e*(u*d)^2*(u*a) := by gcongr <;> omega
    _ = 8*(s*e)*(u*d)^2*(u*a) := by ring
    _ ≤ 8*(5*a^2*d)*(u*d)^2*(u*a) := by gcongr
    _ = 5*(2*(u*a*d))^3 := by ring
    _ < 5*p^3 := by gcongr

private theorem sol_from_e {p e a v d : ℕ} (hp : 0 < p)
    (hf : 4*a*v*d = p*e+1) (h : e ∣ a+v) : Sol p := by
  obtain ⟨u,hu⟩ := h
  have hpos : 0 < 4*a*v*d := by omega
  have hd := Nat.pos_of_mul_pos_left hpos
  have hv := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos)
  have ha := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos))
  have hu' := Nat.pos_of_mul_pos_left (show 0 < e*u by omega)
  have hmul : 4*u*a*d*v = a*p+u+p*v := by
    linarith only [congrArg (· * u) hf,congrArg (p * ·) hu]
  refine ⟨d*u*v,p*d*a*v,d*a*u,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  calc
    _ = (4*u*a*d*v)*(p*d^2*u*v*a) := by ring
    _ = (a*p+u+p*v)*(p*d^2*u*v*a) := by rw [hmul]
    _ = _ := by ring

theorem Windows.sol {p S E B C : ℕ} (hp : p.Prime) (h : Windows p S E B C) : Sol p := by
  rcases h with ⟨s,x,r,hs,_,hlt,hx,hr,ht⟩ | ⟨e,a,v,d,_,_,hf,he⟩ |
      ⟨b,u,s,hb,_,⟨d,hd⟩,hs,hlt,ht,⟨a,ha⟩⟩ | ⟨c,u,a,s,hc,_,rfl,ht,hr⟩
  · exact sol_of_square_modulus hp.pos (dvd_refl _)
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs hlt)).symm hx hr ht
  · exact sol_from_e hp.pos hf he
  · apply sol_of_square_modulus hp.pos (dvd_refl _)
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs hlt)).symm
      (m := b*a) (r := b*u) (by rw [ha]; ring)
    · exact ⟨a^2*d, by rw [hd]; ring⟩
    · rwa [← mul_assoc]
  · exact sol_of_sieve_divisor hp.pos (Nat.pos_of_mul_pos_right hc)
      (Nat.pos_of_mul_pos_left hc) (dvd_refl _) ht (by rwa [mul_assoc])

theorem sol_iff_windows {M S E B C : ℕ} (hp : (4*M+1).Prime) (hm : M % 3 = 0)
    (hsize : 5*(4*M+1)^3 ≤ 8*S*E*B^2*C) :
    Sol (4*M+1) ↔ QuickII M ∨ Windows (4*M+1) S E B C := by
  have h := quick_or_tight hp hm
  exact ⟨fun hs => (h.mp hs).imp_right (fun ht => ht.windows hsize),
    fun hw => hw.elim (fun hq => h.mpr (.inl hq)) (Windows.sol hp)⟩

/-- Cutoffs can be chosen separately at each prime. In particular one
can take the least n for which 8*n^5 ≥ 5*p^3 as all four cutoffs. -/
def WindowCoverage : Prop :=
  ∀ p : ℕ, p.Prime → ThirdResidual p → ¬ QuickII (p/4) →
    ∀ S E B C : ℕ, 5*p^3 ≤ 8*S*E*B^2*C → Windows p S E B C

theorem conjecture_iff_windows : Conjecture ↔ WindowCoverage := by
  constructor
  · intro h p hp hr hq S E B C hsize
    exact ((conjecture_iff_remaining.mp h) p hp hr hq).windows hsize
  · intro h
    apply conjecture_iff_residual.mpr
    intro p hp hr
    by_cases hq : QuickII (p/4)
    · have hm := hr.1.1
      simp [Mordell] at hm
      have he : 4*(p/4)+1 = p := by omega
      have ht := (quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)).mpr (.inl hq)
      rwa [he] at ht
    · exact Windows.sol hp (h p hp hr hq (p^3) 1 1 1 (by simp; omega))

end ESC
