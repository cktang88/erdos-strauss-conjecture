module

public import ESC.SplitPrime

@[expose] public section

/-! A single family of marked solutions, indexed by their canonical input.
The same mark controls the Type I input and every Type II transfer. -/
namespace ESC.Origins

open scoped NumberTheorySymbols

variable {p L g a b d e q : ℕ}

/-- The coprimality normalizes the input, even for composite L. -/
structure Seed (L g a b d e : ℕ) : Prop where
  input : 0 < L
  shift : 0 < g
  left : 0 < a
  right : 0 < b
  coeff : 0 < d
  product : L*g+1 = 4*d*a*b
  sum : a+b = e*g
  reduced : L.Coprime e

def Source (L : ℕ) : Prop := ∃ g a b d e, Seed L g a b d e

/-- One extra congruence specifies the target of this oriented seed. -/
def Incoming (p : ℕ) : Prop :=
  ∃ L g a b d e, Seed L g a b d e ∧ L*g < p ∧ L*g ∣ a+p*b

theorem Seed.canonical (h : Seed L g a b d e) :
    (L*g).gcd (a+b) = g := by
  rw [h.sum,Nat.gcd_mul_right,h.reduced.gcd_eq_one,one_mul]

theorem Seed.solve (h : Seed L g a b d e) :
    Eqn L (d*a*e) (d*b*e) (L*d*a*b) ∧ Sol L := by
  have ha := h.left
  have hb := h.right
  have hd := h.coeff
  have hl := h.input
  have he := Nat.pos_of_mul_pos_right (show 0 < e*g by rw [← h.sum];omega)
  have eq : Eqn L (d*a*e) (d*b*e) (L*d*a*b) := by
    unfold Eqn
    symm
    linear_combination L*d^2*a*b*e^2*h.product + L^2*d^2*a*b*e*h.sum
  exact ⟨eq,_,_,_,by positivity,by positivity,by positivity,eq⟩

private theorem ratio (hq : q+1=4*d*a*b) :
    q ∣ a+p*b ↔ q ∣ p+4*d*a^2 := by
  have hc : q.Coprime (4*d*a) :=
    (show q.Coprime (q+1) by simp).of_dvd_right ⟨b,hq⟩
  rw [← hc.dvd_mul_left,show 4*d*a*(a+p*b)=p+4*d*a^2+q*p by
    symm; linear_combination p*hq,Nat.dvd_add_left (Nat.dvd_mul_right ..)]

/-- The lifted progression can be tested even if g and L share factors. -/
theorem Seed.lift_iff (h : Seed L g a b d e) (hp : 0 < p) :
    L*g ∣ a+p*b ↔ ∃ w, p=1+g*w ∧ L ∣ e+w*b := by
  have hc : g.Coprime b :=
    (show g.Coprime (L*g+1) by simp).of_dvd_right ⟨4*d*a,by rw [h.product,mul_comm b]⟩
  have he (w : ℕ) (hw : p=1+g*w) : a+p*b = (e+w*b)*g := by
    rw [hw]
    linear_combination h.sum
  constructor
  · intro hv
    have hd : g ∣ p-1 := by
      apply hc.dvd_of_dvd_mul_right
      apply (Nat.dvd_add_right (show g ∣ a+b from ⟨e,by rw [h.sum,mul_comm]⟩)).mp
      rw [show a+b+(p-1)*b=a+p*b by linear_combination b * (Nat.sub_add_cancel hp)]
      exact (Nat.dvd_mul_left g L).trans hv
    obtain ⟨w,hw⟩ := hd
    have hw' : p=1+g*w := by omega
    rw [he w hw'] at hv
    exact ⟨w,hw',Nat.dvd_of_mul_dvd_mul_right h.shift hv⟩
  · rintro ⟨w,hw,hd⟩
    rw [he w hw]
    exact Nat.mul_dvd_mul hd (dvd_refl g)

theorem Seed.target_gcd (h : Seed L g a b d e) (hp : 0 < p)
    (hv : L*g ∣ a+p*b) :
    (L*g).gcd (p-1) = g := by
  obtain ⟨w,hw,hd⟩ := (h.lift_iff hp).mp hv
  have hc : L.Coprime w := by
    let k := L.gcd w
    have hk : k ∣ L := Nat.gcd_dvd_left ..
    have hw' : k ∣ w := Nat.gcd_dvd_right ..
    have hke := (Nat.dvd_add_left (dvd_mul_of_dvd_left hw' b)).mp (hk.trans hd)
    exact Nat.dvd_one.mp (h.reduced.gcd_eq_one ▸ (Nat.dvd_gcd hk hke : k ∣ L.gcd e))
  rw [show p-1=w*g by rw [hw,mul_comm w]; omega,Nat.gcd_mul_right,hc.gcd_eq_one,one_mul]

/-- The input is a nonsquare even when the shift absorbs all but
one prime of the modulus, or shares prime factors with the input. -/
theorem Seed.sign (h : Seed L g a b d e) :
    J(-(4*(d:ℤ)*a^2) | L) = -1 := by
  have hl := h.input
  have hg := h.shift
  have ha := h.left
  have hd := h.coeff
  have h4 : 4*d ∣ L*g+1 := ⟨a*b,by rw [h.product];ring⟩
  have h4' : 4*a ∣ L*g+1 := ⟨d*b,by rw [h.product];ring⟩
  have ho : Odd (L*g) :=
    Nat.odd_iff.mpr (by have := (Nat.dvd_mul_right 4 d).trans h4;omega)
  have hj : J(-(4*(d:ℤ)*a^2) | L*g) = -1 := by
    rw [jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four
      (by have := (Nat.dvd_mul_right 4 d).trans h4;omega),
      jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four ho,
      jacobi_of_neg_one hd h4,jacobiSym.pow_left,jacobi_of_neg_one ha h4']
    norm_num
  have hjg : J(-(4*(d:ℤ)*a^2) | g) = J(1 | g) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    have hv : g ∣ 1+4*d*a^2 := by
      apply (Nat.dvd_add_right (Nat.dvd_mul_left g L)).mp
      exact ⟨4*d*a*e,by linear_combination h.product + 4*d*a*h.sum⟩
    exact_mod_cast hv
  rwa [jacobiSym.mul_right' _ hl.ne' hg.ne',hjg,jacobiSym.one_left,mul_one] at hj

theorem Seed.nonsquare (h : Seed L g a b d e) (x : ℕ) : L ≠ x^2 := by
  intro hx
  have hx0 : x ≠ 0 := by have := h.input; rintro rfl; simp_all
  have hj := h.sign
  rw [hx,pow_two x,jacobiSym.mul_right' _ hx0 hx0] at hj
  exact absurd hj (by nlinarith [sq_nonneg (J(-(4*(d:ℤ)*a^2) | x))])

theorem Seed.target_sign (h : Seed L g a b d e) (hv : L*g ∣ a+p*b) :
    J(p | L) = -1 := by
  rw [← h.sign]
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  rw [show -(4*(d:ℤ)*a^2)-p = -((p:ℤ)+4*d*a^2) by ring,dvd_neg]
  exact_mod_cast (Nat.dvd_mul_right L g).trans ((ratio h.product).mp hv)

/-- Any dual row has an intrinsic source, without assumptions on the target. -/
theorem normalize (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hq : q+1=4*d*a*b) :
    ∃ L g e, q=L*g ∧ Seed L g a b d e := by
  have hq' : 0 < q := by rw [mul_assoc,mul_assoc] at hq; omega
  obtain ⟨g,L,e,hg,hc,hqg,hs⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (a+b) hq')
  exact ⟨L,g,e,hqg,Nat.pos_of_mul_pos_right (hqg ▸ hq' : 0 < L*g),
    hg,ha,hb,hd,by rwa [← hqg],hs,hc⟩

theorem Seed.transfer (h : Seed L g a b d e) (hp : p.Prime) (hc : p%12=1)
    (hv : L*g ∣ a+p*b) : QuickII (p/4) :=
  SplitPrime.ClassHit.quick hp hc h.coeff
    ⟨a,L*g,h.left,(ratio h.product).mp hv,b,h.product⟩

/-- Every Type II solution can be replaced by a lift with modulus below p. -/
theorem incoming_iff (hp : p.Prime) (hc : p%12=1) :
    Incoming p ↔ QuickII (p/4) := by
  constructor
  · rintro ⟨L,g,a,b,d,e,h,_,hv⟩
    exact h.transfer hp hc hv
  · intro h
    have he : 4*(p/4)+1=p := by omega
    have hp' : (4*(p/4)+1).Prime := by rwa [he]
    obtain ⟨k,r,hk,hkp,hr,hd⟩ := (Transfer.dual_iff_shortII hp').mpr
      ((Transfer.residual_shortII_iff hp' (by omega)).mpr h)
    obtain ⟨a,b,d,ha,hb,hd',hk',hr'⟩ := TwoModuli.split hk hr
    have hq : 4*k-1+1=4*d*a*b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*k),hk'];ring
    obtain ⟨L,g,e,hqg,hs⟩ := normalize ha hb hd' hq
    refine ⟨L,g,a,b,d,e,hs,by omega,(ratio hs.product).mpr ?_⟩
    rw [← hqg,show 4*d*a^2=4*(a^2*d) by ring,← hr']
    rwa [he] at hd

theorem Incoming.smaller (h : Incoming p) :
    ∃ L, L < p ∧ (∀ x : ℕ, L ≠ x^2) ∧ J(p | L) = -1 ∧ Source L ∧ Sol L := by
  obtain ⟨L,g,a,b,d,e,hs,hl,hv⟩ := h
  exact ⟨L,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hs.shift) hl,
    hs.nonsquare,hs.target_sign hv,⟨g,a,b,d,e,hs⟩,hs.solve.2⟩

theorem source_of_tight (hp : p.Prime) (h : TightI p) : Source p := by
  obtain ⟨u,a,s,b,d,g,hu,ha,hs,hd,hlt,hb,hp',hg,_,_⟩ := h
  have hgb : 0 < g := Nat.pos_of_mul_pos_left (show 0 < u*g by omega)
  have hbb : 0 < b := Nat.pos_of_mul_pos_left (show 0 < s*b by omega)
  have hcp : p.Coprime u := by
    have := Nat.le_mul_of_pos_right (4*u) (Nat.mul_pos ha hd)
    rw [← mul_assoc] at this
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu (by omega))
  refine ⟨g,a,b,d,u,hp.pos,hgb,ha,hbb,hd,?_,hg.symm,hcp⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  linear_combination p*hg + b*hp' - hb

theorem exact (hp : p.Prime) (hc : p%12=1) : Sol p ↔ Source p ∨ Incoming p := by
  have he : 4*(p/4)+1=p := by omega
  have ht := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)
  rw [he] at ht
  rw [incoming_iff hp hc]
  constructor
  · intro h
    exact ((ht.mp h).imp_right (source_of_tight hp)).symm
  · rintro (⟨_,_,_,_,_,h⟩|h)
    · exact h.solve.2
    · exact ht.mpr (.inl h)

theorem conjecture_iff :
    Conjecture ↔ ∀ p : ℕ, p.Prime → Mordell p → Source p ∨ Incoming p := by
  rw [conjecture_iff_primes]
  constructor
  · intro h p hp hm
    exact (exact hp (by simp [Mordell] at hm;omega)).mp (h p hp)
  · intro h p hp
    by_cases hm : Mordell p
    · exact (exact hp (by simp [Mordell] at hm;omega)).mpr (h p hp hm)
    exact sol_of_not_mordell hp hm

end ESC.Origins
