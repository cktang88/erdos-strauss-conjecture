module

public import ESC.GlobalII
public import ESC.InverseMordell
public import ESC.Windows

@[expose] public section

/-! Opposite pairs with a specified negative prime on either affine row. -/

namespace ESC.Negative

open scoped NumberTheorySymbols
open Transfer

variable {p t a b x M q u v d : ℕ}

/-- Removing one occurrence of q leaves two factors with positive
product character. They consume only one copy of the cofactor. -/
structure Pair (p t q u v : ℕ) : Prop where
  prime : q.Prime
  negative : J(q | p) = -1
  lower : 11 ≤ q
  left : 0 < u
  right : 0 < v
  positive : J((u*v : ℕ) | p) = 1
  target : t ∣ u+q*v

def Fixed (p : ℕ) : Prop :=
  ∃ t q u v d : ℕ, t < p ∧ 0 < d ∧ Pair p t q u v ∧ p+t = 4*(q*(u*v))*d

def Reciprocal (p : ℕ) : Prop :=
  ∃ t q u v d : ℕ, t < p^2 ∧ 0 < d ∧ J(d | p) = -1 ∧
    Pair p t q u v ∧ p*t+1 = 4*(q*(u*v))*d

theorem extract (hm : Mordell p) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∣ a+b) (hn : J((a*b : ℕ) | p) = -1) :
    ∃ q u v, Pair p t q u v ∧ a*b = q*(u*v) := by
  obtain ⟨q,hq,hd,hj⟩ := GlobalII.negative_prime (Nat.mul_pos ha hb) hn
  have h11 : 11 ≤ q := by
    by_contra! hl
    have := hm.small_symbol hq.pos hl
    omega
  have aux (u v : ℕ) (he : a*b = q*(u*v)) (ht' : t ∣ u+q*v) :
      Pair p t q u v := by
    have huv := Nat.pos_of_mul_pos_left (he ▸ Nat.mul_pos ha hb : 0 < q*(u*v))
    have hj' : J((u*v : ℕ) | p) = 1 := by
      rw [he,Nat.cast_mul,jacobiSym.mul_left,hj] at hn
      linarith
    exact ⟨hq,hj,h11,Nat.pos_of_mul_pos_right huv,Nat.pos_of_mul_pos_left huv,hj',ht'⟩
  rcases hq.dvd_mul.mp hd with ⟨v,hv⟩|⟨v,hv⟩
  · have he : a*b = q*(b*v) := by rw [hv];ring
    exact ⟨q,b,v,aux b v he (by rwa [← hv,add_comm]),he⟩
  · have he : a*b = q*(a*v) := by rw [hv];ring
    exact ⟨q,a,v,aux a v he (by rwa [← hv]),he⟩

theorem fixed_sign (ho : p%4 = 1) (he : p+t = 4*x) (hc : t.Coprime x)
    (hx : 0 < x) (hd : a*b ∣ x) (ht : t ∣ a+b) :
    J((a*b : ℕ) | p) = -1 := by
  have h4 : t%4 = 3 := by omega
  have hot := Nat.odd_iff.mpr (by omega : t%2 = 1)
  have hco : (a : ℤ).gcd t = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hc.of_dvd_right ((Nat.dvd_mul_right a b).trans hd)).symm
  have hJ : J(b | t) = J(-(a:ℤ) | t) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -(a:ℤ)-b = -((a:ℤ)+b) by ring,dvd_neg]
    exact_mod_cast ht
  have ht' : 4*(a*b) ∣ t+p := by rw [add_comm,he]; exact Nat.mul_dvd_mul_left _ hd
  rw [← sign_flip_modulus (Nat.odd_iff.mpr (by omega : p%2 = 1)) hot
    (Nat.pos_of_dvd_of_pos hd hx) ht',Nat.cast_mul,jacobiSym.mul_left,hJ,
    jacobiSym.neg _ hot,ZMod.χ₄_nat_three_mod_four h4]
  have h := jacobiSym.sq_one' hco
  rw [jacobiSym.pow_left] at h
  linarith

/-- Convert a fixed row to opposite factors whose product divides x. -/
theorem split_square {r : ℕ} (hx : 0 < x) (hc : t.Coprime x)
    (hr : r ∣ x^2) (ht : t ∣ x+r) :
    ∃ a b, a*b ∣ x ∧ t ∣ a+b := by
  obtain ⟨g,a,b,hg,hc',ha,hb⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left r hx)
  have hgx : g ∣ x := ⟨a,by rw [ha,mul_comm]⟩
  have hbg : b ∣ g := by
    apply (hc'.symm.mul_right hc'.symm).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right hg
    rw [← hb, show a*a*g*g = x^2 by rw [ha]; ring]
    exact hr
  refine ⟨a,b,by rw [ha]; exact Nat.mul_dvd_mul_left _ hbg,?_⟩
  apply (hc.of_dvd_right hgx).dvd_of_dvd_mul_right
  rwa [add_mul,←ha,←hb]

theorem of_quick (hp : (4*M+1).Prime) (hm : Mordell (4*M+1))
    (h : QuickII M) : Fixed (4*M+1) := by
  have h3 : M%3 = 0 := by simp [Mordell] at hm; omega
  obtain ⟨j,r,hj,hb,hr,ht⟩ :=
    (fixed_iff_shortII hp).mpr ((residual_shortII_iff hp h3).mpr h)
  let t := 4*j-1
  have he : 4*M+1+t = 4*(M+j) := by unfold t; omega
  have hc : t.Coprime (M+j) := by
    have hco := Nat.coprime_of_lt_prime (show M+j ≠ 0 by omega) (by omega) hp

    rw [show t = 4*(M+j)-(4*M+1) by omega]
    exact ((Nat.coprime_self_sub_left (by omega)).mpr
      ((Nat.coprime_of_lt_prime (by decide : 4 ≠ 0) (by omega) hp).mul_right hco)).of_dvd_right
        (Nat.dvd_mul_left _ _)
  obtain ⟨a,b,hd,ht'⟩ := split_square (by omega) hc hr ht
  have hj' := fixed_sign (by omega) he hc (by omega) hd ht'
  have hab := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨q,u,v,hf,hg⟩ :=
    extract hm (Nat.pos_of_mul_pos_right hab) (Nat.pos_of_mul_pos_left hab) ht' hj'
  obtain ⟨d,hx⟩ := hd
  exact ⟨t,q,u,v,d,by unfold t; omega,
    Nat.pos_of_mul_pos_left (show 0 < a*b*d by omega),hf,by rw [he,hx,hg];ring⟩

theorem Fixed.sol (hp : 0 < p) (h : Fixed p) : Sol p := by
  obtain ⟨t,q,u,v,d,_,hd,hf,he⟩ := h
  have hx : p+t = 4*(u*(q*v)*d) := by rw [he]; ring
  have := hf.left
  have := hf.right
  have := hf.prime.pos
  obtain ⟨k,hk⟩ := hf.target
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < t*k by omega)
  refine ⟨u*(q*v)*d,p*(q*v)*d*k,p*u*d*k,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  have hh : 4*(u*(q*v)*d)*k = p*k+(u+q*v) := by
    linarith only [congrArg (· * k) hx,hk]
  linarith only [congrArg (· * (p^2*u*(q*v)*d^2*k)) hh]

theorem Reciprocal.sol (hp : p.Prime) (h : Reciprocal p) : Sol p := by
  obtain ⟨t,q,u,v,d,_,_,_,hf,he⟩ := h
  have ht : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at he
    have := show 4 ∣ 1 by exact ⟨q*(u*v)*d,by linarith only [he]⟩
    omega
  exact Windows.sol (S:=0) (E:=t+1) (B:=0) (C:=0) hp
    (.inr (.inl ⟨t,u,q*v,d,ht,by omega,by rw [he];ring,hf.target⟩))

theorem of_tight (hm : Mordell p) (h : TightI p) : Reciprocal p := by
  obtain ⟨u,a,s,v,d,e,hu,ha,hs,hd,hsp,hv,hx,he,hse,hJ,_⟩ := h
  have h4 : p%4 = 1 := by simp [Mordell] at hm;omega
  have hp := Nat.odd_iff.mpr (by omega : p%2 = 1)
  have hv' : 0 < v := Nat.pos_of_mul_pos_left (show 0 < s*v by omega)
  have hf : 4*(a*v)*d = p*e+1 := by
    apply Nat.mul_left_cancel hu
    linarith only [hv,congrArg (· * v) hx,congrArg (p * ·) he]
  have hsign : J((a*v : ℕ) | p) = -1 := by
    have hj : J((4*(a*v)*d : ℕ) | p) = J(1 | p) := by
      rw [hf]
      apply jacobiSym.mod_left'
      push_cast
      simp
    rw [Nat.cast_mul,Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,
      Nat.cast_ofNat,jacobiSym.at_four hp,hJ,jacobiSym.one_left] at hj
    linarith
  have hb : 2*a*d < p := by
    have := Nat.le_mul_of_pos_right (4*a*d) hu
    linarith
  have hbound : e < p^2 := by
    have hl := Nat.le_mul_of_pos_right (2*a) hd
    have hl' := Nat.mul_le_mul (show 2*a+1 ≤ p by omega) (show 2*a*d+1 ≤ p by omega)
    nlinarith only [hl',Nat.le_mul_of_pos_left e hs,hse,ha,hd,Nat.mul_pos ha hd]
  obtain ⟨q,i,j,hf',hij⟩ := extract hm ha hv' ⟨u,by rw [← he,mul_comm]⟩ hsign
  exact ⟨e,q,i,j,d,hbound,hd,hJ,hf',by rw [← hf,hij]⟩

theorem exact (hp : p.Prime) (hm : Mordell p) :
    Sol p ↔ Fixed p ∨ Reciprocal p := by
  have h := hm
  simp [Mordell] at h
  have he : 4*(p/4)+1 = p := by omega
  have ht := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)
  constructor
  · intro hs
    rw [he] at ht
    rcases ht.mp hs with hq|hi
    · have hq' := of_quick (M:=p/4) (by rwa [he]) (by rwa [he]) hq
      exact .inl (he ▸ hq')
    · exact .inr (of_tight hm hi)
  · exact Or.rec (Fixed.sol hp.pos) (Reciprocal.sol hp)

end ESC.Negative
