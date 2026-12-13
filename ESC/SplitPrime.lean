module

public import ESC.GlobalII
public import ESC.TwoModuli
public import Mathlib.Data.Nat.Squarefree
public import ESC.SieveDepth

@[expose] public section

/-! Reduction at a splitting modulus in class 3 modulo 4. -/
namespace ESC.SplitPrime
open scoped NumberTheorySymbols
open scoped Classical
variable {p q t i : ℕ}

def Splits (p q : ℕ) : Prop := q%4=3 ∧ ∃ x : ℕ, q ∣ p+x^2

private theorem start (hp : p.Prime) (ho : p%8=1) : ∃ q, Splits p q := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have hn : z ≠ 0 := by intro h; rw [h] at hz; exact hz ⟨0,by simp⟩
  have hcp : p.Coprime 4 := by
    rw [Nat.coprime_comm,Nat.Coprime,Nat.gcd_rec,show p%4=1 by omega]
    simp
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hcp z.val 3
  have hc : a.Coprime (p*4) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have : p ∣ z.val := Nat.modEq_zero_iff_dvd.mp (ha.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      exact hn (by simpa using (ZMod.natCast_eq_zero_iff ..).mpr this)
    · rw [Nat.coprime_comm,Nat.Coprime,Nat.gcd_rec,show a%4=3 from hb]
      decide
  obtain ⟨q,hqp,hq,hm⟩ := Nat.forall_exists_prime_gt_and_modEq p (by have := hp.pos; positivity) hc
  let : Fact q.Prime := ⟨hq⟩
  have h4 : q%4=3 := (hm.of_dvd (Nat.dvd_mul_left ..)).trans hb
  have hneg : J(q | p) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff']
    rwa [show (q:ZMod p)=z by
      rw [← ZMod.natCast_zmod_val z]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr ((hm.of_dvd (Nat.dvd_mul_right ..)).trans ha)]
  have hj : legendreSym q (-(p:ℤ)) = 1 := by
    have hodd : Odd q := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ hodd,ZMod.χ₄_nat_three_mod_four h4,
      jacobiSym.quadratic_reciprocity_one_mod_four (show p%4=1 by omega) hodd,hneg]
    decide
  have hzq : (↑(-(p:ℤ)):ZMod q) ≠ 0 := by
    simp only [Int.cast_neg,Int.cast_natCast,neg_ne_zero]
    exact fun h => Nat.not_dvd_of_pos_of_lt hp.pos hqp ((ZMod.natCast_eq_zero_iff ..).mp h)
  obtain ⟨x,hx⟩ := (legendreSym.eq_one_iff _ hzq).mp hj
  refine ⟨q,h4,x.val,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  simp only [Int.cast_neg, Int.cast_natCast] at hx
  simp [pow_two,← hx]

private theorem smallRoot (hs : Splits p q) :
    ∃ x : ℕ, 2*x < q ∧ q ∣ p+x^2 := by
  obtain ⟨h4,y,hy⟩ := hs
  have hv : (y%q:ℕ) ≡ y [MOD q] := Nat.mod_mod ..
  have h := Nat.modEq_zero_iff_dvd.mpr hy
  have hu := Nat.mod_lt y (show 0 < q by omega)
  by_cases hlt : 2*(y%q)<q
  · exact ⟨y%q,hlt,Nat.modEq_zero_iff_dvd.mp (((hv.pow 2).add_left _).trans h)⟩
  refine ⟨q-y%q,by omega,Nat.modEq_zero_iff_dvd.mp ?_⟩
  have he : (q-y%q)^2 ≡ (y%q)^2 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hu.le]
    simp
  exact (((he.trans (hv.pow 2)).add_left p).trans h)

/-- Reduce by the other factor, halving it when the small root is odd. -/
theorem bound (ho : p%8=1) (hs : Splits p q)
    (hmin : ∀ k, Splits p k → q ≤ k) :
    3*q^2 < 4*p := by
  obtain ⟨x,hx,⟨t,ht⟩⟩ := smallRoot hs
  have hq := hs.1
  have htq : q ≤ t := by
    by_cases he : x%2=0
    · have h4 := congrArg (· % 4) ht
      rw [Nat.add_mod,Nat.mul_mod,hq,Nat.pow_mod] at h4
      have hx2 : (x%4)^2%4=0 := by
        rcases (show x%4=0 ∨ x%4=2 by omega) with h|h <;> rw [h] <;> decide
      rw [hx2] at h4
      exact hmin t ⟨by omega,x,q,by rw [ht,mul_comm]⟩
    · have h8 := congrArg (· % 8) ht
      rw [Nat.add_mod,Nat.mul_mod,ho,Nat.pow_mod] at h8
      have hx2 : (x%8)^2%8=1 := by
        rcases (show x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 by omega) with h|h|h|h <;> rw [h] <;> decide
      rw [hx2] at h8
      have ht6 : t%8=6 := by
        rcases (show q%8=3 ∨ q%8=7 by omega) with h|h <;> rw [h] at h8 <;> omega
      have ht' : t=t/2*2 := by omega
      have := hmin (t/2) ⟨by omega,x,2*q,by rw [ht];linear_combination q*ht'⟩
      omega
  have hlt := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
  nlinarith only [hlt,ht,Nat.mul_le_mul_left q htq]

private theorem factor3 (h4 : q%4=3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q ∧ r%4=3 := by
  have hj : J(-1 | q) = -1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),jacobiSym.one_left,
      ZMod.χ₄_nat_three_mod_four h4,mul_one]
  obtain ⟨r,hr,hd,hn⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have ho : Odd r := (show Odd q from Nat.odd_iff.mpr (by omega)).of_dvd_nat hd
  refine ⟨r,hr,hd,?_⟩
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h|h
  · rw [jacobiSym.neg _ ho,jacobiSym.one_left,ZMod.χ₄_nat_one_mod_four h,mul_one] at hn
    omega
  · exact h

theorem first (hp : p.Prime) (ho : p%8=1) :
    ∃ q, q.Prime ∧ Splits p q ∧ (∀ k, Splits p k → q ≤ k) ∧ 3*q^2 < 4*p := by
  have h := start hp ho
  let q := Nat.find h
  have hs : Splits p q := Nat.find_spec h
  have hm : ∀ k, Splits p k → q ≤ k := fun _ hk => Nat.find_min' h hk
  refine ⟨q,?_,hs,hm,bound ho hs hm⟩
  obtain ⟨h4,x,hx⟩ := hs
  obtain ⟨r,hr,hd,he⟩ := factor3 h4
  have heq : q=r := le_antisymm (hm r ⟨he,x,hd.trans hx⟩) (Nat.le_of_dvd (by omega) hd)
  rwa [heq]


/-- A candidate in the bounded search for a fixed coefficient. -/
structure Candidate (p d i q t : ℕ) : Prop where
  root : 0 < i
  small : 3*d*i^2 < p
  left : q%4=3
  right : t%4=3
  ordered : q ≤ t
  product : p+4*d*i^2=q*t

theorem supply (hp : p.Prime) (ho : p%8=1) :
    ∃ i q t, Candidate p 1 i q t ∧ q.Prime ∧ 2*i < q ∧
      3*q^2 < 4*p ∧ ∀ k, Splits p k → q ≤ k := by
  obtain ⟨q,hq,hs,hm,hb⟩ := first hp ho
  obtain ⟨x,hx,hd⟩ := smallRoot hs
  have h4 := hs.1
  have hqp : q<p := by nlinarith [hq.two_le]
  have hx0 : 0 < x := by
    by_contra! h
    have he : q ∣ p := by simpa [show x=0 by omega] using hd
    rcases (Nat.dvd_prime hp).mp he with h|h <;> omega
  have hv : ∃ i, 0 < i ∧ 2*i < q ∧ q ∣ p+4*i^2 := by
    by_cases he : x%2=0
    · have heq : 2*(x/2)=x := by omega
      exact ⟨x/2,by omega,by omega,by
        rwa [show 4*(x/2)^2=x^2 by linear_combination (2*(x/2)+x)*heq]⟩
    have hc : (q-x)^2 ≡ x^2 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub (by omega)]
      simp
    refine ⟨(q-x)/2,by omega,by omega,?_⟩
    rw [show 4*((q-x)/2)^2=(q-x)^2 by
      have he' : 2*((q-x)/2)=q-x := by omega
      linear_combination (2*((q-x)/2)+(q-x))*he']
    exact Nat.modEq_zero_iff_dvd.mp ((hc.add_left p).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  obtain ⟨i,hi,hlt,⟨t,ht⟩⟩ := hv
  have ht4 : t%4=3 := by
    have h := congrArg (· % 4) ht
    rw [Nat.add_mul_mod_self_left,Nat.mul_mod,h4] at h
    omega
  have hl := hm t ⟨ht4,2*i,q,by rw [mul_pow];linarith⟩
  exact ⟨i,q,t,⟨hi,by nlinarith [Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)],
    h4,ht4,hl,by simpa using ht⟩,hq,hlt,hb,hm⟩

/-- d is the square class parameter in the Type II norm p+4*d*i². -/
def ClassHit (p d : ℕ) : Prop :=
  ∃ i q, 0 < i ∧ q ∣ p+4*d*i^2 ∧ 4*d*i ∣ q+1

theorem ClassHit.quick {d : ℕ} (hp : p.Prime) (hc : p%12=1) (hd : 0 < d)
    (hit : ClassHit p d) : QuickII (p/4) := by
  obtain ⟨i,q,hi,hq,hdiv⟩ := hit
  have eq : 4*(p/4)+1 = p := by omega
  have hp' : (4*(p/4)+1).Prime := by rwa [eq]
  exact (GlobalII.rescue hp' (by omega) hd hi (by rwa [eq]) hdiv).1

theorem ClassHit.square {d a : ℕ} (ha : 0 < a) (hit : ClassHit p (a^2*d)) :
    ClassHit p d := by
  obtain ⟨i,q,hi,hq,hdiv⟩ := hit
  exact ⟨a*i,q,by positivity,by rwa [show 4*d*(a*i)^2=4*(a^2*d)*i^2 by ring],
    dvd_trans ⟨a,by ring⟩ hdiv⟩

private theorem order_hit {v b d : ℕ} (hd : 0 < d) (hp : 12 < p) (ho : p%4=1) (hi : 0 < i)
    (hl : i ≤ v) (he : p+t=4*d*i*v) (hc : b*t=i+v) :
    ∃ a q t, Candidate p d a q t ∧ (4*d*a ∣ q+1 ∨ 4*d*a ∣ t+1) := by
  have ht : t%4=3 := by rw [mul_assoc,mul_assoc] at he;omega
  have hb : 0 < b := Nat.pos_of_mul_pos_right (show 0 < b*t by omega)
  have hh : 3*d*i^2 < p := by
    have ht' := Nat.le_mul_of_pos_left t hb
    by_cases h : d*i ≤ 2
    · have : i ≤ 2 := (Nat.le_mul_of_pos_left i hd).trans h
      nlinarith [Nat.mul_le_mul_right i h]
    have hm := Nat.mul_le_mul_left (d*i) hl
    nlinarith only [hm,he,hc,ht',Nat.mul_le_mul_right i (show 3 ≤ d*i by omega),
      Nat.mul_le_mul_right v (show 3 ≤ d*i by omega),hi,hl,
      Nat.mul_le_mul_left (d*i-1) hl, Nat.sub_add_cancel (show 1 ≤ d*i by omega)]
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*d*i*b ≠ 0 by positivity)
  have hq' : 4*d*i*b=q+1 := hq
  have hx : q%4=3 := by rw [mul_assoc,mul_assoc] at hq';omega
  have hm : p+4*d*i^2=q*t := by
    linear_combination he + t*hq' - 4*d*i*hc
  rcases le_total q t with h|h
  · exact ⟨i,q,t,⟨hi,hh,hx,ht,h,hm⟩,Or.inl ⟨b,hq'.symm⟩⟩
  · exact ⟨i,t,q,⟨hi,hh,ht,hx,h,hm.trans (mul_comm ..)⟩,Or.inr ⟨b,hq'.symm⟩⟩

theorem bounded_iff {d : ℕ} (hd : 0 < d) (hp : 12 < p) (ho : p%4=1) :
    ClassHit p d ↔ ∃ i q t, Candidate p d i q t ∧ (4*d*i ∣ q+1 ∨ 4*d*i ∣ t+1) := by
  constructor
  · rintro ⟨i,q,hi,⟨t,ht⟩,⟨b,hb⟩⟩

    have h : 4*d*i*i < 4*d*i*(b*t) := by
      nlinarith only [hp,ht,congrArg (· * t) hb,Nat.zero_le t]
    have hv : i < b*t := Nat.lt_of_mul_lt_mul_left h
    obtain ⟨v,he⟩ := Nat.exists_eq_add_of_le hv.le
    have heq : p+t=4*d*i*v := by
      nlinarith only [ht,congrArg (· * t) hb,congrArg (4*d*i * ·) he]
    rcases le_total i v with hl|hl
    · exact order_hit hd hp ho hi hl heq he
    · rw [add_comm i v] at he
      rw [mul_right_comm] at heq
      exact order_hit hd hp ho (by omega) hl heq he
  · rintro ⟨i,q,t,H,h|h⟩
    · exact ⟨i,q,H.root,⟨t,by rw [H.product]⟩,h⟩
    · exact ⟨i,t,H.root,⟨q,by rw [H.product,mul_comm q]⟩,h⟩


/-- Partition the entire Type II test by the squarefree part of the dual divisor. -/
theorem complete (hp : p.Prime) (hc : p%12=1) :
    QuickII (p/4) ↔ ∃ d, 0 < d ∧ Squarefree d ∧ ClassHit p d := by
  have he : 4*(p/4)+1=p := by omega
  have hp' : (4*(p/4)+1).Prime := by rwa [he]
  constructor
  · intro h
    obtain ⟨k,r,hk,_,hr,hd⟩ := (Transfer.dual_iff_shortII hp').mpr
      ((Transfer.residual_shortII_iff hp' (by omega)).mpr h)
    obtain ⟨i,b,D,hi,_,hD,hk',hr'⟩ := TwoModuli.split hk hr
    have hit : ClassHit p D := by
      refine ⟨i,4*k-1,hi,?_,b,?_⟩
      · rw [he,hr'] at hd
        rwa [show 4*D*i^2=4*(i^2*D) by ring]
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*k),hk']
        ring
    obtain ⟨a,d,heq,hs⟩ := exists_sq_mul_squarefree D
    rw [← heq] at hit hD
    have ha : 0 < a := by by_contra! h0;simp [show a=0 by omega] at hD
    exact ⟨d,Nat.pos_of_mul_pos_left hD,hs,hit.square ha⟩
  · rintro ⟨d,hd,_,hh⟩
    exact hh.quick hp hc hd

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem table :
    ∀ j : Fin 183, ∀ i : Fin 275, let q := 4*j.val+3
      q ∣ 225289+4*i.val^2 →
        ¬ (4*i.val ∣ q+1 ∨ 4*i.val ∣ (225289+4*i.val^2)/q + 1) := by
  decide +kernel

/-- The guaranteed supply need not include a hit in this class. -/
theorem countertest :
    Nat.Prime 225289 ∧ (∀ a : ℕ, 0 < a → ¬ ClassHit 225289 (a^2)) ∧
      ClassHit 225289 2 ∧ QuickII (225289/4) := by
  have hp : Nat.Prime 225289 := by norm_num
  have he : ClassHit 225289 2 := ⟨4,2591,by decide,by decide,by decide⟩
  refine ⟨hp,?_,he,he.quick hp (by decide) (by decide)⟩
  intro a ha h
  have h1 : ClassHit 225289 1 := ClassHit.square ha (by rwa [mul_one])
  obtain ⟨i,q,t,H,hh⟩ := (bounded_iff (by decide) (by decide) (by decide)).mp h1
  have hq := H.left
  have hl := H.small
  have ht := H.product
  change 3*i^2 < 225289 at hl
  change 225289+4*i^2=q*t at ht
  have hi : i < 275 := by
    by_contra! hi
    have := Nat.pow_le_pow_left hi 2
    omega
  have hq' : q < 732 := by nlinarith [Nat.mul_le_mul_left q H.ordered]
  have htab := table ⟨q/4,by omega⟩ ⟨i,hi⟩
  dsimp only at htab
  rw [show 4*(q/4)+3=q by omega,ht,Nat.mul_div_cancel_left _ (by omega : 0 < q)] at htab
  exact htab (Nat.dvd_mul_right ..) hh

end ESC.SplitPrime
