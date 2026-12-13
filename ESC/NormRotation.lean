module

public import ESC.ReflectMark
public import ESC.GlobalII
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! Rotating a negative coordinate by a square in the quadratic ring.
The resulting primes can change even when all original coordinates miss. -/
namespace ESC.NormRotation

open scoped NumberTheorySymbols

variable {p D E U h k q : ℕ}

def value (D E U h : ℕ) := (h^2-D)*E + 2*h*U

/-- The square identity also prevents the rotated coordinate from vanishing
modulo p. No bound on the coordinate or on the quotient of the norm is needed. -/
theorem negative (hp : p.Prime) (hn : p ∣ U^2+D*E^2)
    (hj : J(E | p) = -1) (hd : D < h^2) (hb : h^2+D < p) :
    J(value D E U h | p) = -1 := by
  have hc : ¬ p ∣ E := by
    intro he
    have : J(E | p) = J(0 | p) :=
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr he))
    rw [hj,jacobiSym.zero_left hp.one_lt] at this
    contradiction
  have hs : ¬ p ∣ h*E+U := by
    intro hs
    have hsum : (h^2+D)*E^2+(U+h*E)*U = U^2+D*E^2+(h*E+U)*(h*E) := by ring
    have hm : p ∣ (h^2+D)*E^2 := by
      apply (Nat.dvd_add_left (show p ∣ (U+h*E)*U by
        rw [add_comm]; exact dvd_mul_of_dvd_left hs _)).mp
      rw [hsum]
      exact dvd_add hn (dvd_mul_of_dvd_left hs _)
    exact (hp.dvd_mul.mp hm).elim (Nat.not_dvd_of_pos_of_lt (by omega) hb)
      (fun he => hc (hp.dvd_of_dvd_pow he))
  have ht : ((h*E+U : ℕ) : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast,Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hs) |>.gcd_eq_one]
  have heq : E * value D E U h + (U^2+D*E^2) = (h*E+U)^2 := by
    unfold value
    linear_combination E^2 * (Nat.sub_add_cancel hd.le)
  have he : J((E * value D E U h : ℕ) | p) = J(((h*E+U)^2 : ℕ) | p) := by
    apply jacobiSym.mod_left'
    apply Int.natCast_modEq_iff.mpr
    rw [← heq]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr hn).symm.add_left (E * value D E U h))
  rw [Nat.cast_mul,jacobiSym.mul_left,hj,Nat.cast_pow,jacobiSym.sq_one' ht] at he
  omega

theorem supply (hp : p.Prime) (hn : p ∣ U^2+D*E^2)
    (hj : J(E | p) = -1) (hd : D < h^2) (hb : h^2+D < p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ value D E U h ∧ J(q | p) = -1 := by
  have hs := negative hp hn hj hd hb
  apply GlobalII.negative_prime _ hs
  by_contra! h0
  rw [show value D E U h = 0 by omega,Nat.cast_zero,jacobiSym.zero_left hp.one_lt] at hs
  contradiction

/-- Elimination of the second coordinate controls every repeated prime. -/
theorem collision (hq : q.Prime) (hh : D < h^2) (hk : D < k^2) (hlt : h < k)
    (he : ¬ q ∣ E) (hx : q ∣ value D E U h) (hy : q ∣ value D E U k) :
    q ∣ k-h ∨ q ∣ h*k+D := by
  have eq : (k-h)*(h*k+D)*E + k*value D E U h = h*value D E U k := by
    unfold value
    linear_combination (h*k+D)*E * (Nat.sub_add_cancel hlt.le)
      + k*E * (Nat.sub_add_cancel hh.le) - h*E * (Nat.sub_add_cancel hk.le)
  have hd : q ∣ (k-h)*(h*k+D)*E :=
    (Nat.dvd_add_left (dvd_mul_of_dvd_right hx k)).mp
      (eq.symm ▸ (dvd_mul_of_dvd_right hy h : q ∣ h*value D E U k))
  exact hq.dvd_mul.mp ((hq.dvd_mul.mp hd).resolve_right he)

/-- An active rotation cannot reuse a prime of E away from 2h. -/
theorem fresh (hc : E.Coprime U) (hq : q.Prime) (h2 : ¬ q ∣ 2*h)
    (hx : q ∣ value D E U h) : ¬ q ∣ E := by
  intro he
  have hd : q ∣ 2*h*U := (Nat.dvd_add_right
    (dvd_mul_of_dvd_right he (h^2-D))).mp hx
  exact hq.not_dvd_one ((Nat.dvd_gcd he ((hq.dvd_mul.mp hd).resolve_left h2)).trans
    (by rw [hc.gcd_eq_one]))

/-- For D=5 the rotations at 3 and 5 avoid one another even at the
smallest possible negative prime, since 5*3+5=20. -/
theorem triple (hp : p.Prime) (hm : Mordell p) (hl : 30 < p)
    (hn : p ∣ U^2+5*E^2) (hj : J(E | p) = -1) (hc : E.Coprime U) :
    ∃ x y z : ℕ, x.Prime ∧ y.Prime ∧ z.Prime ∧
      x ∣ E ∧ y ∣ 2*E+3*U ∧ z ∣ 2*E+U ∧
      J(x | p) = -1 ∧ J(y | p) = -1 ∧ J(z | p) = -1 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have high (r : ℕ) (hr : r.Prime) (hs : J(r | p) = -1) : 11 ≤ r := by
    by_contra! h
    have := hm.small_symbol hr.pos h
    omega
  have hE : 0 < E := by
    by_contra! h0
    rw [show E=0 by omega,Nat.cast_zero,jacobiSym.zero_left hp.one_lt] at hj
    contradiction
  obtain ⟨x,hx,dx,jx⟩ := GlobalII.negative_prime hE hj
  obtain ⟨y,hy,dy,jy⟩ := supply (h:=3) hp hn hj (by decide) (by norm_num; omega)
  obtain ⟨z,hz,dz,jz⟩ := supply (h:=5) hp hn hj (by decide) (by norm_num; omega)
  have ly := high y hy jy
  have lz := high z hz jz
  have ny := fresh hc hy (Nat.not_dvd_of_pos_of_lt (by decide) (by norm_num; omega)) dy
  have nz := fresh hc hz (Nat.not_dvd_of_pos_of_lt (by decide) (by norm_num; omega)) dz
  have dy' : y ∣ 2*(2*E+3*U) := by
    rw [show 2*(2*E+3*U) = value 5 E U 3 by unfold value; norm_num; ring]
    exact dy
  have dz' : z ∣ 10*(2*E+U) := by
    rw [show 10*(2*E+U) = value 5 E U 5 by unfold value; norm_num; ring]
    exact dz
  refine ⟨x,y,z,hx,hy,hz,dx,(hy.dvd_mul.mp dy').resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
    (hz.dvd_mul.mp dz').resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),jx,jy,jz,?_,?_,?_⟩
  · rintro rfl; contradiction
  · rintro rfl; contradiction
  rintro rfl
  rcases collision hy (by decide) (by decide) (by decide) ny dy dz with h|h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by norm_num; omega) h
  change y ∣ 20 at h
  have h' : y ∣ 2 ∨ y ∣ 10 := hy.dvd_mul.mp h
  exact h'.elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

/-- The quadratic lattice is available in all six classes. Either sign of a
square root works for the norm, and one sign ensures primitivity. -/
theorem seed (hp : p.Prime) (hm : Mordell p) (he : E.Prime) (hl : E < p) :
    ∃ U : ℕ, U < p ∧ E.Coprime U ∧ p ∣ U^2+5*E^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have h4 : p%4 = 1 := by simp [Mordell] at hm; omega
  have h5 := hm.small_symbol (d:=5) (by decide) (by decide)
  have hj : legendreSym p (-5) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four h4,one_mul]
    exact_mod_cast h5
  have hz : (↑(-5:ℤ):ZMod p) ≠ 0 := by
    intro hz
    have := (legendreSym.eq_zero_iff p _).mpr hz
    omega
  obtain ⟨z,hs⟩ := (legendreSym.eq_one_iff _ hz).mp hj
  let y := z * E
  have hlt : y.val < p := y.val_lt
  have hh : y^2+5*(E:ZMod p)^2=0 := by
    push_cast at hs
    unfold y
    rw [mul_pow,pow_two z,← hs]
    ring
  have hn : 0 < y.val := by
    apply ZMod.val_pos.mpr
    have hne : z ≠ 0 := fun h => hz (by simp [hs,h])
    exact mul_ne_zero hne (fun h => Nat.not_dvd_of_pos_of_lt he.pos hl
      ((ZMod.natCast_eq_zero_iff ..).mp h))
  by_cases h : E ∣ y.val
  · refine ⟨p-y.val,by omega,he.coprime_iff_not_dvd.mpr ?_,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
    · intro h'
      have hd : E ∣ p := by simpa [Nat.sub_add_cancel hlt.le] using dvd_add h' h
      exact (hp.eq_one_or_self_of_dvd E hd).elim he.ne_one hl.ne
    simpa [Nat.cast_sub hlt.le] using hh
  refine ⟨y.val,hlt,he.coprime_iff_not_dvd.mpr h,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  simpa using hh

/-- This is supply of labels only. No solution or exclusion is assumed. -/
theorem available (hp : p.Prime) (hm : Mordell p) :
    ∃ E U y z : ℕ, E.Prime ∧ E < p ∧ U < p ∧ E.Coprime U ∧ p ∣ U^2+5*E^2 ∧
      y.Prime ∧ z.Prime ∧ y ∣ 2*E+3*U ∧ z ∣ 2*E+U ∧
      J(E | p) = -1 ∧ J(y | p) = -1 ∧ J(z | p) = -1 ∧ E ≠ y ∧ E ≠ z ∧ y ≠ z := by
  have hl : 30 < p := by have := hp.one_lt; simp [Mordell] at hm; omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have hv0 := ZMod.val_pos.mpr (show v ≠ 0 by intro e; rw [e] at hv; exact hv ⟨0,by simp⟩)
  have hvj : J(v.val | p) = -1 := by
    rwa [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff',ZMod.natCast_zmod_val]
  obtain ⟨E,he,hd,hj⟩ := GlobalII.negative_prime hv0 hvj
  have he' := (Nat.le_of_dvd hv0 hd).trans_lt v.val_lt
  obtain ⟨U,hU,hc,hn⟩ := seed hp hm he he'
  obtain ⟨x,y,z,hx,hy,hz,dx,dy,dz,_,jy,jz,h1,h2,h3⟩ := triple hp hm hl hn hj hc
  rw [(he.eq_one_or_self_of_dvd x dx).resolve_left hx.ne_one] at h1 h2
  exact ⟨E,U,y,z,he,he',hU,hc,hn,hy,hz,dy,dz,hj,jy,jz,h1,h2,h3⟩

/-- The first example uses the shorter of the two linear factors. -/
theorem example51769 :
    51769 ∣ 20741^2+5*1818^2 ∧ J(1818 | 51769) = -1 ∧
    19 ∣ 2*1818+20741 ∧ J(19 | 51769) = -1 ∧ Sol 51769 := by
  refine ⟨by decide,by norm_num,by decide,by norm_num,?_⟩
  exact ReflectMark.Reflected.solve (M:=12942) (q:=19) (by decide) (.inl rfl)
    ⟨682,63,232562,by decide,by decide,by decide⟩

/-- All three negative prime factors of one rotated coordinate give rows. -/
theorem example1194769 :
    1194769 ∣ 916322^2+5*264543^2 ∧ J(264543 | 1194769) = -1 ∧
    23*37*107 ∣ 2*264543+3*916322 ∧
    J(23 | 1194769) = -1 ∧ J(37 | 1194769) = -1 ∧ J(107 | 1194769) = -1 ∧
    ReflectMark.Reflected 298692 23 1 ∧ ReflectMark.Reflected 298692 37 1 ∧
    ReflectMark.Reflected 298692 107 1 ∧ Sol 1194769 := by
  have hx : ReflectMark.Reflected 298692 23 1 := ⟨12987,35,27,by decide,by decide,by decide⟩
  refine ⟨by decide,by norm_num,by decide,by norm_num,by norm_num,by norm_num,hx,
    ⟨8073,35,13,by decide,by decide,by decide⟩,⟨2792,207,487204,by decide,by decide,by decide⟩,
    ReflectMark.Reflected.solve (q:=23) (by decide) (.inl rfl) hx⟩

end ESC.NormRotation
