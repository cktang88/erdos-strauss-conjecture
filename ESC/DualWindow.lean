module

public import ESC.SharedLabel
public import ESC.InverseCenter
public import ESC.Character
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! A complementary residue in the reciprocal row has a realization on
the direct row, using the factor p on just one of the denominators. -/
namespace ESC.DualWindow

open scoped NumberTheorySymbols
open SharedLabel

variable {p t G q r H T : ℕ}

def Window (t G q : ℕ) : Prop :=
  ∃ x y : ℕ, x*y ∣ G ∧ (t ∣ q*x+y ∨ t ∣ x+4*G*q*y)

def Cover (t G : ℕ) : Prop :=
  (∀ x : ℕ, x ∣ G → J(x | t) = 1) ∧
  ∀ q : ℕ, J(q | t) = -1 → Window t G q

theorem direct (hp : 0 < p) (he : p+t = 4*G*q*r) (h : Window t G q) :
    AtOffset p t := by
  obtain ⟨x,y,⟨d,hd⟩,h|h⟩ := h
  · exact atOffset_of_pair hp (x:=G*q*r) (by rw [he]; ring)
      (u:=q*x) (v:=y) ⟨p*y*d*r, by rw [hd]; ring⟩ ⟨p*x*d*q*r, by rw [hd]; ring⟩ h
  · apply atOffset_of_pair hp (x:=G*q*r) (by rw [he]; ring)
      (u:=r*x) (v:=p*y) ⟨p*y*d*q, by rw [hd]; ring⟩ ⟨x*d*q*r, by rw [hd]; ring⟩
    apply (Nat.dvd_add_left (Nat.dvd_mul_right t y)).mp
    rw [show r*x+p*y+t*y = r*(x+4*G*q*y) by linear_combination y*he]
    exact dvd_mul_of_dvd_right h _

theorem reciprocal (he : p*t+1 = 4*G*q*r) (h : Window t G q) :
    Unitary.Opposite p t := by
  obtain ⟨x,y,⟨d,hd⟩,h|h⟩ := h
  · exact ⟨q*x,d*r,y,by rw [he,hd]; ring,h⟩
  · refine ⟨r*x,d*q,y,by rw [he,hd]; ring,?_⟩
    apply (Nat.dvd_add_left (show t ∣ p*t*y from dvd_mul_of_dvd_left (Nat.dvd_mul_left ..) _)).mp
    rw [show r*x+y+p*t*y = r*(x+4*G*q*y) by linear_combination y*he]
    exact dvd_mul_of_dvd_right h _

theorem direct_iff (hp : p.Prime) (hm : p%8=1) (ht : 0 < t) (hl : t < p)
    (he : p+t=4*(G*H)) (hc : Cover t G) :
    AtOffset p t ↔ ∃ q : ℕ, q ∣ H ∧ J(q | p) = -1 := by
  have hr : Row p t (G*H) := ⟨ht,.inr ⟨he,hl⟩⟩
  have h4 : p%4=1 := by omega
  constructor
  · rintro ⟨x,y,z,hx,hxp,hy,hz,heq⟩
    have hrow : Row p t x := ⟨ht,.inr ⟨hx,hl⟩⟩
    obtain ⟨q,hq,_,hd,hn⟩ := nonresidue_factor hp hm hxp (by omega) ⟨y,z,hy,hz,heq⟩
    have hd' : q ∣ G*H := (show x = G*H by omega) ▸ hd
    rcases hq.dvd_mul.mp hd' with h|h
    · have := (hrow.transfer h4 hd).trans hn
      rw [hc.1 q h] at this
      omega
    exact ⟨q,h,hn⟩
  · rintro ⟨q,hd,hn⟩
    have h := hc.2 q ((hr.transfer h4 (dvd_mul_of_dvd_right hd G)).trans hn)
    obtain ⟨r,rfl⟩ := hd
    exact direct hp.pos (r:=r) (by rw [he];ring) h

theorem reciprocal_iff (hp : p.Prime) (hm : p%4=1) (ht : t%4=3)
    (he : p*t+1=4*(G*T)) (hc : Cover t G) :
    Unitary.Opposite p t ↔ ∃ q : ℕ, q ∣ T ∧ J(q | p) = -1 := by
  have hr : Row p t (G*T) := ⟨by omega,.inl he⟩
  constructor
  · rintro ⟨a,d,b,hf,hs⟩
    have eq : G*T=d*a*b := by linarith
    have ha : a ∣ G*T := ⟨d*b,by rw [eq];ring⟩
    have hb : b ∣ G*T := ⟨d*a,eq.trans (mul_comm ..)⟩
    have ho : Odd t := Nat.odd_iff.mpr (by omega)
    have hh : J(a | t) = J(-(b:ℤ) | t) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show -(b:ℤ)-a = -((a:ℤ)+b) by ring, dvd_neg]
      exact_mod_cast hs
    rw [jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four ht,hr.transfer hm ha,
      hr.transfer hm hb] at hh
    have hn : ∃ u : ℕ, u ∣ G*T ∧ J(u | p) = -1 := by
      rcases jacobiSym.trichotomy a p with h|h|h
      · exact (hr.nonzero hp ha h).elim
      · exact ⟨b,hb,by omega⟩
      exact ⟨a,ha,h⟩
    obtain ⟨u,hu,hu'⟩ := hn
    obtain ⟨x,q,hx,hq,rfl⟩ := Nat.dvd_mul.mp hu
    have hx' := (hr.transfer hm (dvd_mul_of_dvd_left hx T)).symm.trans (hc.1 x hx)
    rw [Nat.cast_mul,jacobiSym.mul_left,hx',one_mul] at hu'
    exact ⟨q,hq,hu'⟩
  · rintro ⟨q,hd,hn⟩
    have h := hc.2 q ((hr.transfer hm (dvd_mul_of_dvd_right hd G)).trans hn)
    obtain ⟨r,rfl⟩ := hd
    exact reciprocal (r:=r) (by rw [he];ring) h

/-- A single sign test on a product, even for noncoprime cofactors. -/
theorem both (hp : p.Prime) (hm : p%8=1) (ht : t%4=3) (hl : t < p)
    (he : p+t=4*(G*H)) (hf : p*t+1=4*(G*T)) (hc : Cover t G) :
    AtOffset p t ∨ Unitary.Opposite p t ↔ ∃ q : ℕ, q ∣ H*T ∧ J(q | p) = -1 := by
  rw [direct_iff hp hm (by omega) hl he hc,reciprocal_iff hp (by omega) ht hf hc]
  constructor
  · rintro (⟨q,hd,hn⟩|⟨q,hd,hn⟩)
    · exact ⟨q,dvd_mul_of_dvd_left hd T,hn⟩
    exact ⟨q,dvd_mul_of_dvd_right hd H,hn⟩
  rintro ⟨q,hd,hn⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  rw [Nat.cast_mul,jacobiSym.mul_left] at hn
  rcases jacobiSym.trichotomy a p with h|h|h
  · simp [h] at hn
  · exact Or.inr ⟨b,hb,by simpa [h] using hn⟩
  exact Or.inl ⟨a,ha,h⟩

theorem cover31 : Cover 31 10 := by
  constructor
  · intro x hd
    have := Nat.le_of_dvd (by decide : 0 < 10) hd
    interval_cases x <;> norm_num at hd <;> norm_num
  intro q hn
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have h : q^15%31=30 := by
    have e := legendreSym.eq_pow 31 q
    rw [jacobiSym.legendreSym.to_jacobiSym,hn,Int.cast_neg,Int.cast_one,Int.cast_natCast] at e
    have eq : ((q^15 : ℕ) : ZMod 31) = -1 := by rw [Nat.cast_pow]; exact e.symm
    rw [← ZMod.val_natCast,eq]; rfl
  have table : ∀ a : Fin 31, a.val^15%31=30 →
      a.val=3 ∨ a.val=6 ∨ a.val=11 ∨ a.val=12 ∨ a.val=13 ∨ a.val=15 ∨
      a.val=17 ∨ a.val=21 ∨ a.val=22 ∨ a.val=23 ∨ a.val=24 ∨ a.val=26 ∨
      a.val=27 ∨ a.val=29 ∨ a.val=30 := by decide
  rw [Nat.pow_mod] at h
  have hh := table ⟨q%31,by omega⟩ h
  dsimp only at hh
  rcases hh with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨10,1,by decide,.inl (by omega)⟩
  · exact ⟨5,1,by decide,.inl (by omega)⟩
  · exact ⟨1,5,by decide,.inr (by omega)⟩
  · exact ⟨1,2,by decide,.inr (by omega)⟩
  · exact ⟨2,5,by decide,.inl (by omega)⟩
  · exact ⟨2,1,by decide,.inl (by omega)⟩
  · exact ⟨2,1,by decide,.inr (by omega)⟩
  · exact ⟨1,10,by decide,.inl (by omega)⟩
  · exact ⟨2,5,by decide,.inr (by omega)⟩
  · exact ⟨10,1,by decide,.inr (by omega)⟩
  · exact ⟨1,1,by decide,.inr (by omega)⟩
  · exact ⟨1,5,by decide,.inl (by omega)⟩
  · exact ⟨5,1,by decide,.inr (by omega)⟩
  · exact ⟨1,2,by decide,.inl (by omega)⟩
  · exact ⟨1,1,by decide,.inl (by omega)⟩

theorem both31 (hp : p.Prime) (hl : 31 < p) (hm : p%40=9) :
    AtOffset p 31 ∨ Unitary.Opposite p 31 ↔
    ∃ q : ℕ, q ∣ ((p+31)/40) * ((31*p+1)/40) ∧ J(q | p) = -1 :=
  both hp (by omega) (by decide) hl (by omega) (by omega) cover31

end ESC.DualWindow
