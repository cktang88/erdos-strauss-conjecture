module

public import ESC.PairBound

@[expose] public section

/-! An exact Type I test using the least positive inverse of -p modulo 4g. -/

namespace ESC.Inverse

open scoped NumberTheorySymbols

variable {p g r t c s e a : ℕ}

/-- The remainders r and t are positive and strictly below 4g.
The product relation determines the quotient c without factoring. -/
def Data (p g r t c : ℕ) : Prop :=
  0 < r ∧ r < 4*g ∧ 0 < t ∧ t < 4*g ∧ r*t = 4*g*c+1 ∧ 4*g ∣ r+p

/-- A hit either occurs at the least residues, or a single lift of
one residue moves c to a divisor of g. The lift may have several periods. -/
def Hit (p : ℕ) : Prop :=
  ∃ g r t c, 0 < g ∧ 2*g < p ∧ Data p g r t c ∧
    (c ∣ g ∨ (22*c < g ∧ ∃ a k, 0 < k ∧ a ∣ g ∧ 11*a ≤ g ∧
      (a = c+k*r ∨ a = c+k*t)))

private theorem produce (hp : 0 < p) (hg : 0 < g) (ha : a ∣ g)
    (hs : 4*g ∣ s+p) (he : s*e = 4*g*a+1) : Sol p := by
  have ha' := Nat.pos_of_dvd_of_pos ha hg
  obtain ⟨u,hu⟩ := hs
  have hu' := Nat.pos_of_mul_pos_left (show 0 < 4*g*u by omega)
  apply sol_of_sieve_divisor (s:=s) hp hu' ha' (dvd_refl p)
  · apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left s a)).mpr
    exact ⟨u*e, by linarith only [congrArg (a * ·) hu,congrArg (u * ·) he]⟩
  · obtain ⟨d,rfl⟩ := ha
    exact ⟨d,by rw [hu]; ring⟩

/-- A constructive sufficient condition for any positive input. -/
theorem solve (hp : 0 < p) (hg : 0 < g) (hf : Data p g r t c)
    (ha : a ∣ g) {k : ℕ} (h : a = c+k*r ∨ a = c+k*t) : Sol p := by
  obtain ⟨_,_,_,_,he,hs⟩ := hf
  rcases h with rfl|rfl
  · exact produce hp hg ha hs (e:=t+4*g*k) (by linarith only [he])
  · have hd : 4*g ∣ r+4*g*k+p := by
      rw [add_right_comm]
      exact Nat.dvd_add hs (Nat.dvd_mul_right _ _)
    exact produce hp hg ha hd (e:=t) (by linarith only [he])

theorem Hit.sol (hp : 0 < p) (hh : Hit p) : Sol p := by
  obtain ⟨g,r,t,c,hg,_,hf,h⟩ := hh
  rcases h with hd | ⟨_,a,k,_,ha,_,h⟩
  · exact solve hp hg hf hd (k:=0) (Or.inl (by simp))
  · exact solve hp hg hf ha (k:=k) h

private theorem normalize {x z : ℕ} (hg : 0 < g)
    (he : x*z = 4*g*a+1) :
    ∃ r c k, 0 < r ∧ r < 4*g ∧ r*z = 4*g*c+1 ∧
      x = r+4*g*k ∧ a = c+k*z := by
  let k := x/(4*g)
  let r := x%(4*g)
  have hx : x = r+4*g*k := (Nat.mod_add_div x (4*g)).symm
  have h0 : r*z + 4*g*(k*z) = 4*g*a+1 := by linarith only [he,congrArg (· * z) hx]
  have hk : k*z ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*g) (show a+1 ≤ k*z by omega)
    nlinarith only [h0,this,hg,Nat.zero_le (r*z)]
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hk
  have h1 : r*z = 4*g*c+1 := by linarith only [h0,congrArg (4*g * ·) hc]
  exact ⟨r,c,k,Nat.pos_of_mul_pos_right (show 0 < r*z by omega),
    Nat.mod_lt x (by omega),h1,hx,by omega⟩

/-- At most one of the original factors can exceed 4g. Reducing a large
factor modulo 4g changes a by an exact multiple of the other factor. -/
theorem reduce (hg : 0 < g) (ha : a ∣ g) (hs : 4*g ∣ s+p)
    (he : s*e = 4*g*a+1) :
    ∃ r t c k, Data p g r t c ∧ (a = c+k*r ∨ a = c+k*t) := by
  have hb := Nat.le_of_dvd hg ha
  have hh : s < 4*g ∨ e < 4*g := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul h.1 h.2,he,Nat.mul_le_mul_left g hb,
      Nat.mul_le_mul hg hg, hg]
  rcases hh with h|h
  · obtain ⟨t,c,k,ht,ht',hm,_,ha'⟩ := normalize hg (by rw [mul_comm]; exact he : e*s = _)
    exact ⟨s,t,c,k,⟨Nat.pos_of_mul_pos_right (show 0 < s*e by omega),h,ht,ht',
      (mul_comm ..).trans hm,hs⟩,.inl ha'⟩
  · obtain ⟨r,c,k,hr,hr',hm,hx,ha'⟩ := normalize hg he
    have hd : 4*g ∣ r+p := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (4*g) k)).mpr
      rwa [add_right_comm,←hx]
    exact ⟨r,e,c,k,⟨hr,hr',Nat.pos_of_mul_pos_left (show 0 < s*e by omega),h,hm,hd⟩,.inr ha'⟩

/-- The least residues exceed the quotient of their product. -/
theorem quotient_lt (hf : Data p g r t c) : c < r ∧ c < t := by
  obtain ⟨hr,hr',ht,ht',he,_⟩ := hf
  constructor
  · by_contra! h
    have := Nat.mul_le_mul h (le_of_lt ht')
    nlinarith
  · by_contra! h
    have := Nat.mul_le_mul (le_of_lt hr') h
    omega

/-- With d a nonresidue, a nonzero lift can occur only when 22c<g. -/
theorem of_factors {d : ℕ} (hm : Mordell p) (hd : 0 < d) (hJ : J(d | p) = -1)
    (ha : 0 < a) (hb : 2*a*d < p) (hf : s ∣ 4*a^2*d+1) (hs : 4*a*d ∣ s+p) : Hit p := by
  obtain ⟨e,he⟩ := hf
  have h11 : 11 ≤ d := by
    by_contra! hlt
    have := hm.small_symbol hd hlt
    omega
  let g := a*d
  have hg : 0 < g := Nat.mul_pos ha hd
  have hag : a ∣ g := Nat.dvd_mul_right _ _
  obtain ⟨r,t,c,k,hf,heq⟩ := reduce hg hag (by rwa [show 4*g = 4*a*d by unfold g; ring])
    (s:=s) (e:=e) (by rw [← he]; unfold g; ring)
  have hlow : 11*a ≤ g := by unfold g; rw [mul_comm]; exact Nat.mul_le_mul_left _ h11
  refine ⟨g,r,t,c,hg,by simpa [g,mul_assoc] using hb,hf,?_⟩
  by_cases hk : k = 0
  · simp [hk] at heq
    exact .inl (heq ▸ hag)
  have hk' : 0 < k := by omega
  have hc := quotient_lt hf
  have hca : 2*c < a := by
    rcases heq with h|h
    · have := Nat.le_mul_of_pos_left r hk'
      omega
    · have := Nat.le_mul_of_pos_left t hk'
      omega
  exact .inr ⟨by omega,a,k,hk',hag,hlow,heq⟩

theorem of_squarefree (hm : Mordell p) (h : SquarefreeHit p) : Hit p := by
  obtain ⟨d,a,s,hd,_,hJ,ha,hb,_,_,hf,hs⟩ := h
  exact of_factors hm hd hJ ha hb hf hs

/-- At the unresolved inputs this two-progression test loses no solution. -/
theorem exact_test (hp : p.Prime) (hr : ThirdResidual p) (hn : ¬ QuickII (p/4)) :
    Sol p ↔ Hit p := by
  refine ⟨fun h => of_squarefree hr.1.1 ?_, Hit.sol hp.pos⟩
  have hm := hr.1.1
  simp [Mordell] at hm
  have he : 4*(p/4)+1 = p := by omega
  have ht := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)
  rw [he] at ht
  exact ((ht.mp h).resolve_left hn).squarefree hp hr

/-- At these four primes no division rule from the earlier search
found a witness. Each quotient here divides the chosen g directly. -/
theorem four_hits :
    Hit 729242089 ∧ Hit 1232993689 ∧ Hit 1642843129 ∧ Hit 2494340809 := by
  refine ⟨⟨58,31,15,2,by decide,by decide,?_,Or.inl (by decide)⟩,
    ⟨338,567,31,13,by decide,by decide,?_,Or.inl (by decide)⟩,
    ⟨406,143,159,14,by decide,by decide,?_,Or.inl (by decide)⟩,
    ⟨1226,327,15,1,by decide,by decide,?_,Or.inl (by decide)⟩⟩
  all_goals unfold Data; decide

/-- Every eligible g has a residue and an inverse. This step does not
assume a solution. -/
theorem exists_data (hp : p.Prime) (ho : p%4 = 1) (hg : 0 < g) (hb : 2*g < p) :
    ∃ r t c, Data p g r t c := by
  have : NeZero (4*g) := ⟨by omega⟩
  have hc : p.Coprime (4*g) :=
    (hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      have := hp.two_le
      omega) : p.Coprime 4).mul_right (Nat.coprime_of_lt_prime (by omega) (by omega) hp)
  let r := (-(p : ZMod (4*g))).val
  let t := (-(p : ZMod (4*g))⁻¹).val
  have hr := ZMod.val_lt (-(p : ZMod (4*g)))
  have ht := ZMod.val_lt (-(p : ZMod (4*g))⁻¹)
  have hd : 4*g ∣ r+p := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    simp [r]
  have he : r*t ≡ 1 [MOD 4*g] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [r,t,Nat.cast_mul,Nat.cast_one,ZMod.natCast_zmod_val,neg_mul_neg]
    exact ZMod.coe_mul_inv_eq_one p hc
  have hx : 1 ≤ r*t := by
    by_contra! h
    rw [show r*t = 0 by omega] at he
    change 0%(4*g) = 1%(4*g) at he
    rw [Nat.mod_eq_of_lt (by omega : 1 < 4*g),Nat.zero_mod] at he
    contradiction
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hx).mp he.symm
  exact ⟨r,t,c,Nat.pos_of_mul_pos_right hx,hr,Nat.pos_of_mul_pos_left hx,ht,by omega,hd⟩

theorem Data.unique {R T C : ℕ} (h : Data p g r t c) (h' : Data p g R T C) :
    r = R ∧ t = T ∧ c = C := by
  obtain ⟨hr,hl,_,ht,he,hd⟩ := h
  obtain ⟨_,hL,_,hT,hE,hD⟩ := h'
  have hmod := Nat.ModEq.add_right_cancel' p
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hD).symm)
  have hrR : r = R := by
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hL] at hmod
  subst R
  have h1 : r*t ≡ 1 [MOD 4*g] := by rw [he]; simp [Nat.ModEq]
  have h2 : r*T ≡ 1 [MOD 4*g] := by rw [hE]; simp [Nat.ModEq]
  have htT : t ≡ T [MOD 4*g] := by
    calc
      t = 1*t := (one_mul _).symm
      _ ≡ r*T*t [MOD 4*g] := h2.symm.mul_right _
      _ = r*t*T := by ring
      _ ≡ 1*T [MOD 4*g] := h1.mul_right _
      _ = T := one_mul _
  unfold Nat.ModEq at htT
  rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hT] at htT
  subst T
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*g) (by omega)⟩

/-- A quotient which does not divide g can still work at that modulus. -/
theorem lift_example :
    Data 9666001 169 123 11 2 ∧ ¬ 2 ∣ 169 ∧ Hit 9666001 := by
  have h : Data 9666001 169 123 11 2 := by unfold Data; decide
  exact ⟨h,by decide,169,123,11,2,by decide,by decide,h,
    Or.inr ⟨by decide,13,1,by decide,by decide,by decide,Or.inr (by decide)⟩⟩

end ESC.Inverse
