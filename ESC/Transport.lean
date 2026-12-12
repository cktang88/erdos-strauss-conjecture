module

public import ESC.PairBound

@[expose] public section

/-! Transfer at a fixed Type I offset by reallocating factors of the denominator. -/

namespace ESC.Transport

/-- At the same offset s, replace (u*r,a*t) by (u*b,a*c).
The product falls strictly whenever b*c < r*t. -/
theorem move {p s u a r t b c d : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < p)
    (hx : s+p = 4*(u*r)*(a*t)*(d*(b*c))) (hy : s ∣ (a*t)*p+u*r)
    (he : r*c ≡ t*b [MOD s]) :
    s ∣ (a*c)*p+u*b ∧ s+p = 4*(u*b)*(a*c)*(d*(r*t)) := by
  have hc : s.Coprime t := by
    have hsp := Nat.coprime_of_lt_prime hs.ne' hlt hp
    exact (Nat.coprime_self_add_right.mpr hsp.symm).of_dvd_right
      ⟨4*u*r*a*d*b*c,by rw [hx]; ring⟩
  refine ⟨hc.dvd_of_dvd_mul_left ?_,by rw [hx]; ring⟩
  rw [show t*(a*c*p+u*b) = a*t*p*c+u*(t*b) by ring]
  apply Nat.modEq_zero_iff_dvd.mp
  apply ((he.symm.mul_left u).add_left _).trans
  rw [show a*t*p*c+u*(r*c) = (a*t*p+u*r)*c by ring]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hy _)

/-- Opposite residues in the same comparison force a full Type II hit. -/
theorem opposite {p s u a r t b c d : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hs : 0 < s) (hlt : s < p) (hx : s+p = 4*(u*r)*(a*t)*(d*(b*c)))
    (he : s ∣ r*c+t*b) : QuickII (p/4) := by
  have hm := hr.1.1
  simp [Mordell] at hm
  have h4 : 4*(p/4)+1 = p := by omega
  have hp' : (4*(p/4)+1).Prime := by rwa [h4]
  apply (Transfer.residual_shortII_iff hp' (by omega)).mp
  apply (Transfer.fixed_iff_shortII hp').mp
  let w := u*a*d
  let j := (s+1)/4
  have h₁ : s+p = 4*(w*(r*c)*(t*b)) := by unfold w; rw [hx]; ring
  have h₂ : p/4+j = w*(r*c)*(t*b) := by unfold j; omega
  refine ⟨j,w*(r*c)^2,by unfold j; omega,by unfold j; omega,?_⟩
  unfold Transfer.FixedAt
  rw [h₂, show 4*j-1 = s by unfold j; omega]
  refine ⟨⟨w*(t*b)^2, by ring⟩,?_⟩
  rw [show w*(r*c)*(t*b)+w*(r*c)^2 = (r*c+t*b)*(w*(r*c)) by ring]
  exact dvd_mul_of_dvd_left he _

/-- At any fixed successful Type I offset, choose a least-product pair.
Across the two divisor lists, equality of residues then occurs only at (1,1). -/
theorem minimum {p s U A : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < p)
    (hx : 4*U*A ∣ s+p) (hy : s ∣ A*p+U) :
    ∃ u a : ℕ, 0 < u ∧ 0 < a ∧ u*a ≤ U*A ∧ 4*u*a ∣ s+p ∧ s ∣ a*p+u ∧
      ∀ r t, r ∣ u → t ∣ a → r ≡ t [MOD s] → r = 1 ∧ t = 1 := by
  classical
  have ex : ∃ m : ℕ, ∃ u a, m = u*a ∧ 4*u*a ∣ s+p ∧ s ∣ a*p+u :=
    ⟨_,U,A,rfl,hx,hy⟩
  obtain ⟨u,a,he,hd,h⟩ := Nat.find_spec ex
  have hb := Nat.find_min' ex (m := U*A) ⟨U,A,rfl,hx,hy⟩
  rw [he] at hb
  have hu : 0 < u := by by_contra! h₀; simp [show u = 0 by omega] at hd; omega
  have ha : 0 < a := by by_contra! h₀; simp [show a = 0 by omega] at hd; omega
  refine ⟨u,a,hu,ha,hb,hd,h,?_⟩
  rintro r t ⟨i,hi⟩ ⟨j,hj⟩ hrt
  obtain ⟨d,hd⟩ := hd
  rw [hi,hj,mul_comm r i,mul_comm t j] at hd h he
  obtain ⟨h',hd'⟩ := move (u := i) (a := j) (r := r) (t := t) (d := d)
    (b := 1) (c := 1) hp hs hlt (by simpa using hd) h (by simpa using hrt)
  simp only [mul_one] at h' hd'
  have hl := Nat.find_min' ex (m := i*j) ⟨i,j,rfl,⟨_,hd'⟩,h'⟩
  rw [he,show i*r*(j*t) = i*j*(r*t) by ring] at hl
  have hi' := Nat.pos_of_mul_pos_left (show 0 < r*i by omega)
  have hj' := Nat.pos_of_mul_pos_left (show 0 < t*j by omega)
  have hrt' : r*t ≤ 1 := Nat.le_of_mul_le_mul_left
    (by rw [mul_one]; exact hl) (Nat.mul_pos hi' hj')
  have hr := Nat.pos_of_mul_pos_right (show 0 < r*i by omega)
  have ht := Nat.pos_of_mul_pos_right (show 0 < t*j by omega)
  have := Nat.le_mul_of_pos_right r ht
  have := Nat.le_mul_of_pos_left t hr
  omega

private theorem chain {s : ℕ} (L : List ℕ)
    (hL : ∀ r ∈ L, 1 < r) (hp : 0 < L.prod) (hc : s.Coprime L.prod)
    (h : ∀ d, d ∣ L.prod → d ≡ 1 [MOD s] → d = 1) :
    L.length + 1 ≤ (divisorSupport s L.prod).card := by
  induction L with
  | nil =>
    apply Finset.card_pos.mpr
    refine ⟨1,Finset.mem_image.mpr ⟨1,?_,Nat.cast_one⟩⟩
    simp
  | cons q L ih =>
    simp only [List.prod_cons, List.length_cons] at *
    have hq := hL q List.mem_cons_self
    have hL' := Nat.pos_of_mul_pos_left hp
    obtain ⟨hq',hc'⟩ := Nat.coprime_mul_iff_right.mp hc
    have h₁ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) hL' hc'
      (fun d hd => h d (dvd_mul_of_dvd_right hd q))
    let B := (divisorSupport s L.prod).image ((q : ZMod s) * ·)
    have h₂ : B.card = (divisorSupport s L.prod).card :=
      Finset.card_image_of_injective _ ((ZMod.isUnit_iff_coprime q s).mpr hq'.symm).mul_right_injective
    have h₃ : (1 : ZMod s) ∉ B := by
      intro he
      obtain ⟨a,ha,hqa⟩ := Finset.mem_image.mp he
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
      have hd' := (Nat.mem_divisors.mp hd).1
      have hd'' := Nat.pos_of_dvd_of_pos hd' hL'
      have eq : q*d = 1 := h _ (Nat.mul_dvd_mul_left q hd')
        ((ZMod.natCast_eq_natCast_iff ..).mp (by rw [Nat.cast_mul,Nat.cast_one,hqa]))
      have := Nat.le_mul_of_pos_right q hd''
      omega
    have h₄ : insert 1 B ⊆ divisorSupport s (q*L.prod) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact Finset.mem_image.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩,Nat.cast_one⟩
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨q*d,Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left q (Nat.mem_divisors.mp hd).1,hp.ne'⟩,Nat.cast_mul ..⟩
    apply le_trans _ (Finset.card_le_card h₄)
    rw [Finset.card_insert_of_notMem h₃,h₂]
    omega

/-- Counting prime factors with multiplicity at a reduced pair.
The two chains meet only at 1, so the denominator needs at least this
many distinct divisor residues. -/
theorem chain_bound {s u a x : ℕ} (hu : 0 < u) (ha : 0 < a) (hx : 0 < x)
    (hc : s.Coprime x) (hd : u*a ∣ x)
    (h : ∀ r t, r ∣ u → t ∣ a → r ≡ t [MOD s] → r = 1 ∧ t = 1) :
    u.primeFactorsList.length + a.primeFactorsList.length + 1 ≤
      (divisorSupport s x).card := by
  have bound (n : ℕ) (hn : 0 < n) (hn' : n ∣ x)
      (he : ∀ d, d ∣ n → d ≡ 1 [MOD s] → d = 1) :
      n.primeFactorsList.length + 1 ≤ (divisorSupport s n).card := by
    have hz := Nat.prod_primeFactorsList hn.ne'
    have hc' := hc.of_dvd_right hn'
    simpa only [hz] using chain n.primeFactorsList
      (fun _ hf => (Nat.prime_of_mem_primeFactorsList hf).one_lt)
      (by rwa [hz]) (by rwa [hz]) (by rwa [hz])
  have hu' := dvd_trans (Nat.dvd_mul_right u a) hd
  have ha' := dvd_trans (Nat.dvd_mul_left a u) hd
  have bu := bound u hu hu' (fun _ hr he => (h _ 1 hr (one_dvd _) he).1)
  have ba := bound a ha ha' (fun _ ht he => (h 1 _ (one_dvd _) ht he.symm).2)
  have hi : divisorSupport s u ∩ divisorSupport s a ⊆ {1} := by
    intro z hz
    obtain ⟨hu₁,ha₁⟩ := Finset.mem_inter.mp hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp ha₁
    have hr' := (h r t (Nat.mem_divisors.mp hr).1 (Nat.mem_divisors.mp ht).1
      ((ZMod.natCast_eq_natCast_iff ..).mp e.symm)).1
    simp [hr']
  have sub (n : ℕ) (hn : n ∣ x) : divisorSupport s n ⊆ divisorSupport s x := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨r,Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mem_divisors.mp hr).1 hn,hx.ne'⟩,rfl⟩
  have hi' := Finset.card_le_card hi
  rw [Finset.card_singleton] at hi'
  have h₁ := Finset.card_le_card (Finset.union_subset (sub u hu') (sub a ha'))
  have h₂ := Finset.card_union_add_card_inter (divisorSupport s u) (divisorSupport s a)
  omega

/-- Moving to a product dividing the quarter index forces Type II,
even if the original pair has no Type II divisor. -/
theorem escape {p s u a r t b c d : ℕ} (hp : p.Prime) (hr : ThirdResidual p)
    (hs : 0 < s) (hlt : s < p)
    (hx : s+p = 4*(u*r)*(a*t)*(d*(b*c))) (hy : s ∣ (a*t)*p+u*r)
    (he : r*c ≡ t*b [MOD s]) (hb : (u*b)*(a*c) ∣ p/4) : QuickII (p/4) := by
  obtain ⟨hv,hd⟩ := move hp hs hlt hx hy he
  have hm := hr.1.1
  simp [Mordell] at hm
  have h4 : 4*(p/4)+1 = p := by omega
  have hu : 0 < u*b := by
    by_contra! h
    rw [show u*b = 0 by omega] at hd
    simp at hd
    omega
  have ha : 0 < a*c := by
    by_contra! h
    rw [show a*c = 0 by omega] at hd
    simp at hd
    omega
  have h₁ : 4*(u*b)*(a*c) ∣ 4*(p/4) := by
    rw [mul_assoc 4]
    exact Nat.mul_dvd_mul_left _ hb
  have h₂ : 4*(u*b)*(a*c) ∣ s+1 := by
    apply (Nat.dvd_add_left h₁).mp
    rw [show s+1+4*(p/4) = s+p by omega]
    exact ⟨_,hd⟩
  rw [← h4] at hv
  exact Linear.quick_of_divisor (by rwa [h4]) (by omega) hu ha hv h₂

/-- No choice of the divisor at the old pair works. -/
theorem blocked_815809 :
    ¬ ∃ y : ℕ, y ∣ 191*815809+2 ∧ 4*2*191 ∣ y+1 := by
  rintro ⟨y,hy,h⟩
  rw [show 191*815809+2 = 11*(13*(13*(79*1061))) by decide] at hy
  obtain ⟨a,f,ha,hf,rfl⟩ := Nat.dvd_mul.mp hy
  obtain ⟨b,g,hb,hg,rfl⟩ := Nat.dvd_mul.mp hf
  obtain ⟨c,i,hc,hi,rfl⟩ := Nat.dvd_mul.mp hg
  obtain ⟨d,e,hd,he,rfl⟩ := Nat.dvd_mul.mp hi
  have ha' := (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp ha
  have hb' := (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hb
  have hc' := (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hc
  have hd' := (Nat.dvd_prime (by norm_num : Nat.Prime 79)).mp hd
  have he' := (Nat.dvd_prime (by norm_num : Nat.Prime 1061)).mp he
  rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;>
    rcases hc' with rfl|rfl <;> rcases hd' with rfl|rfl <;>
    rcases he' with rfl|rfl <;> revert h <;> decide

/-- Reallocating the factor 3 converts the old Type I witness into a
smaller Type I pair whose same divisor also works for Type II. -/
theorem transfer_815809 :
    143 ∣ 191*815809+2 ∧ 143+815809 = 4*2*191*(178*3) ∧
    (1 : ℕ) ≡ 191*3 [MOD 143] ∧ 143 ∣ 815809+6 ∧ 24 ∣ 143+1 ∧
    24 ∣ 143+815809 := by decide

/-- A strict descent from a coprime pair needs at least one cross product
to reach the modulus. This also applies to arbitrary pairs sharing s. -/
theorem gap {r t b c s : ℕ} (hc : r.Coprime t) (hb : 0 < b) (hc' : 0 < c)
    (h : r*c ≡ t*b [MOD s]) (hsmall : b*c < r*t) :
    s ≤ r*c ∨ s ≤ t*b := by
  by_contra! hlt
  have he : r*c = t*b := by
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hlt.1,Nat.mod_eq_of_lt hlt.2] at h
  have hr : r ∣ b := hc.dvd_of_dvd_mul_left ⟨c,he.symm⟩
  have ht : t ∣ c := hc.symm.dvd_of_dvd_mul_left ⟨b,he⟩
  exact hsmall.not_ge (Nat.mul_le_mul (Nat.le_of_dvd hb hr) (Nat.le_of_dvd hc' ht))

theorem pair_gap {p s U A u a : ℕ} (hcop : U.Coprime A) (hu : 0 < u) (ha : 0 < a)
    (h₁ : s ∣ A*p+U) (h₂ : s ∣ a*p+u) (hd : u*a < U*A) :
    s ≤ U*a ∨ s ≤ A*u := by
  apply gap hcop hu ha _ hd
  apply Nat.ModEq.add_left_cancel' (A*a*p)
  rw [show A*a*p+U*a = (A*p+U)*a by ring,show A*a*p+A*u = (a*p+u)*A by ring]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₁ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₂ _)).symm

end ESC.Transport
