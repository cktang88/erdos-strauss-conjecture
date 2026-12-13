module

public import ESC.SquareRow
public import ESC.Mixing

@[expose] public section

/-! Divisor tests on an unrestricted row. A common factor with the
input changes the solution type and cannot simply be cancelled. -/
namespace ESC.FreeRow

open scoped NumberTheorySymbols

variable {p q W s E X t h D r : ℕ}

theorem opposite (he : p*t+1=4*h) (hd : D ∣ h^2) (hs : t ∣ 4*D+1) :
    Unitary.Opposite p t := by
  obtain ⟨a,b,⟨d,hf⟩,hab⟩ := (Mixing.target (q:=1) (by rw [mul_one];exact he)).mp
    ⟨D,hd,hs⟩
  exact ⟨a,d,b,by rw [he,hf];ring,by simpa using hab⟩

/-- No input-one reciprocal row can satisfy the marked condition. -/
theorem no_one (he : t+1=4*h) (hd : D ∣ h^2) (hs : t ∣ 4*D+1) : False := by
  obtain ⟨a,d,b,hf,hab⟩ := opposite (p:=1) (by simpa using he) hd hs
  rw [one_mul] at hf
  have hx := Nat.pos_of_mul_pos_right (show 0 < 4*d*a*b by omega)
  have ha := Nat.pos_of_mul_pos_left hx
  have hd' := Nat.pos_of_mul_pos_right hx
  have hb := Nat.pos_of_mul_pos_left (show 0 < 4*d*a*b by omega)
  have := Nat.le_of_dvd (by omega : 0 < a+b) hab
  have hda := Nat.le_mul_of_pos_left a (show 0 < d by omega)
  nlinarith [Nat.mul_le_mul_right b hda,Nat.le_mul_of_pos_right a hb,
    Nat.le_mul_of_pos_left b ha]

private theorem split (hp : p.Prime) (hd : E ∣ p*h^2) :
    E ∣ h^2 ∨ ∃ D, E=p*D ∧ D ∣ h^2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  rcases hp.eq_one_or_self_of_dvd a ha with rfl|rfl
  · left;simpa using hb
  · exact .inr ⟨b,rfl,hb⟩

/-- At s = pt, removing one p from the linear mark makes a reciprocal
mark at t. Its remaining divisor is forced to contain a second p. -/
theorem singular_linear (hp : p.Prime) (he : t+1=4*h)
    (hd : E ∣ p*h^2) (hs : t ∣ 1+4*E) : Sol p := by
  rcases split hp hd with h|⟨D,rfl,hD⟩
  · exact (no_one he h (by rwa [add_comm])).elim
  obtain ⟨C,hC⟩ := hD
  have hc : C ∣ h^2 := ⟨D,by rw [hC,mul_comm]⟩
  have hv : t ∣ p+4*C := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right t (p*(t+2)))).mp
    rw [show p+4*C+t*(p*(t+2))=(1+4*(p*D))*(4*C) by
      linear_combination p*(t+1+4*h)*he + 16*p*hC]
    exact dvd_mul_of_dvd_left hs _
  exact sol_of_square_modulus hp.pos (one_dvd p) (Nat.coprime_one_right _) he hc
    (by simpa using hv)

/-- For the quadratic mark, either the reduced modulus gives a dual
solution or it contains another p and gives a reciprocal solution. -/
theorem singular_square (hp : p.Prime) (he : t+1=4*h)
    (hd : E ∣ p*h^2) (hs : t ∣ p+4*E) : Sol p := by
  rcases split hp hd with h|⟨D,rfl,hD⟩
  · exact sol_of_square_modulus hp.pos (one_dvd p) (Nat.coprime_one_right _) he h
      (by simpa using hs)
  rw [show p+4*(p*D)=p*(4*D+1) by ring] at hs
  by_cases hdv : p ∣ t
  · obtain ⟨m,rfl⟩ := hdv
    obtain ⟨_,_,_,_,_,H⟩ := Hinge.source hp
      (opposite he hD (Nat.dvd_of_mul_dvd_mul_left hp.pos hs))
    exact H.solve.2
  exact (no_one he hD
    ((hp.coprime_iff_not_dvd.mpr hdv).symm.dvd_of_dvd_mul_left hs)).elim

theorem regular_linear (hp : 0 < p) (he : p+s=4*X) (hc : s.Coprime p)
    (hd : E ∣ X^2) (hs : s ∣ p+4*E) : Sol p := by
  have hx : 0 < X := by omega
  have h4 : s.Coprime (4*X) := by
    rw [← he,add_comm]; exact Nat.coprime_self_add_right.mpr hc
  have hv : s ∣ X+E := by
    apply (h4.of_dvd_right (Nat.dvd_mul_right 4 X)).dvd_of_dvd_mul_left
    rw [show 4*(X+E)=(p+4*E)+s by omega]
    exact dvd_add hs dvd_rfl
  obtain ⟨a,b,⟨d,hd'⟩,⟨k,hk⟩⟩ := Negative.split_square hx
    (h4.of_dvd_right (Nat.dvd_mul_left X 4)) hd hv
  have h1 := Nat.pos_of_mul_pos_right (show 0 < a*b*d by omega)
  have ha := Nat.pos_of_mul_pos_right h1
  have hb := Nat.pos_of_mul_pos_left h1
  have hd0 := Nat.pos_of_mul_pos_left (show 0 < a*b*d by omega)
  have hk0 := Nat.pos_of_mul_pos_left (show 0 < s*k by omega)
  rw [hd'] at he
  refine ⟨a*b*d,p*b*d*k,p*a*d*k,by positivity,by positivity,by positivity,?_⟩
  have hh : 4*(a*b*d)*k = p*k+(a+b) := by rw [← he,add_mul,hk]
  unfold Eqn
  linear_combination (p^2*a*b*d^2*k)*hh

/-- A single divisibility test on the row suffices, with no coprimality
or shortness hypothesis. -/
theorem solve (hp : p.Prime) (ho : p%4=1) (he : p+s=4*X) (hd : E ∣ X^2)
    (hs : s ∣ p+4*E ∨ s ∣ p^2+4*E) : Sol p := by
  by_cases hps : p ∣ s
  · obtain ⟨t,rfl⟩ := hps
    have he' : p*(t+1)=4*X := by rw [← he];ring
    have h4 : 4 ∣ t+1 := by
      have := congrArg (· % 4) he'
      rw [Nat.mul_mod,ho] at this
      omega
    obtain ⟨h,hh⟩ := h4
    have hx : X=p*h := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      rw [← he',hh];ring
    have hv : p ∣ 4*E := by
      rcases hs with hs|hs
      · exact (Nat.dvd_add_right (dvd_refl p)).mp ((Nat.dvd_mul_right ..).trans hs)
      · exact (Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp
          ((Nat.dvd_mul_right ..).trans hs)
    have hnp : ¬p ∣ 4 := fun h => by
      have := Nat.le_of_dvd (by decide) h
      have := hp.two_le
      omega
    obtain ⟨F,rfl⟩ := (hp.dvd_mul.mp hv).resolve_left hnp
    have hf : F ∣ p*h^2 := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rwa [show p*(p*h^2)=X^2 by rw [hx];ring]
    rcases hs with hs|hs
    · apply singular_linear hp hh hf
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rwa [show p*(1+4*F)=p+4*(p*F) by ring]
    · apply singular_square hp hh hf
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rwa [show p*(p+4*F)=p^2+4*(p*F) by ring]
  have hc := (hp.coprime_iff_not_dvd.mpr hps).symm
  rcases hs with hs|hs
  · exact regular_linear hp.pos he hc hd hs
  · exact sol_of_square_modulus hp.pos dvd_rfl hc (by rwa [add_comm] : s+p=4*X)
      hd (by rwa [← sq])

/-- One test for a prescribed prime. The same expression includes q = p. -/
def At (p q : ℕ) : Prop :=
  ∃ W s D : ℕ, p+s=4*q*W ∧ D ∣ W^2 ∧ s ∣ p^2+4*q*D

def Hit (p : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ J(q | p) ≠ 1 ∧ At p q

theorem one_copy (hp : p.Prime) (ho : p%4=1) (he : p+s=4*q*W) (hd : D ∣ W^2)
    (hs : s ∣ p+4*q*D ∨ s ∣ p^2+4*q*D) : Sol p := by
  apply solve hp ho (X:=q*W) (E:=q*D) (s:=s) (by rw [he];ring)
  · rw [mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  · simpa only [mul_assoc] using hs

theorem At.sol (hp : p.Prime) (ho : p%4=1) (h : At p q) : Sol p := by
  obtain ⟨W,s,D,he,hd,hs⟩ := h
  exact one_copy hp ho he hd (.inr hs)

variable {M : ℕ}

/-- At the input prime the offset absorbs a whole p. -/
theorem diagonal (hp : (4*M+1).Prime) (h3 : M%3=0) :
    At (4*M+1) (4*M+1) ↔ QuickII M := by
  have h := (Transfer.dual_iff_shortII hp).trans (Transfer.residual_shortII_iff hp h3)
  constructor
  · rintro ⟨W,s,D,he,hd,hs⟩
    have hw : 0 < W := Nat.pos_of_mul_pos_left (show 0 < 4*(4*M+1)*W by omega)
    have ht : s=(4*M+1)*(4*W-1) := by
      rw [Nat.mul_sub,mul_one,show (4*M+1)*(4*W)=4*(4*M+1)*W by ring]
      omega
    have halt : Transfer.DualAt M W D := by
      refine ⟨hd,Nat.dvd_of_mul_dvd_mul_left hp.pos ?_⟩
      rwa [← ht,show (4*M+1)*(4*M+1+4*D)=(4*M+1)^2+4*(4*M+1)*D by ring]
    obtain ⟨j,hj,hb,H,_⟩ := Transfer.dual_to_fixed hw halt
    exact (Transfer.residual_shortII_iff hp h3).mp
      ((Transfer.fixed_iff_shortII hp).mp ⟨j,D,hj,hb,H⟩)
  · intro H
    obtain ⟨W,D,hw,_,hd,hs⟩ := h.mpr H
    have ht : 4*W-1+1=4*W := by omega
    refine ⟨W,(4*M+1)*(4*W-1),D,?_,hd,?_⟩
    · linear_combination (4*M+1)*ht
    · rw [show (4*M+1)^2+4*(4*M+1)*D=(4*M+1)*(4*M+1+4*D) by ring]
      exact Nat.mul_dvd_mul_left _ hs

/-- Any negative prime factor of the coefficient can be reserved. -/
theorem of_tight (h : TightI p) :
    ∃ q : ℕ, q.Prime ∧ J(q | p) = -1 ∧ At p q := by
  obtain ⟨u,a,s,v,d,_,_,_,_,hd,_,hv,he,_,_,hj,_⟩ := h
  obtain ⟨q,hq,⟨b,hb⟩,hn⟩ := GlobalII.negative_prime hd hj
  subst d
  refine ⟨q,hq,hn,u*a*b,s,b*u^2,?_,⟨a^2*b,by ring⟩,?_⟩
  · rw [add_comm,he];ring
  · apply (Nat.dvd_add_left (Nat.dvd_mul_right s p)).mp
    exact ⟨4*q*b*u*v,by linear_combination p*he - 4*q*b*u*hv⟩

theorem exact (hp : (4*M+1).Prime) (h3 : M%3=0) :
    Sol (4*M+1) ↔ Hit (4*M+1) := by
  constructor
  · intro h
    rcases (quick_or_tight hp h3).mp h with hf|ht
    · refine ⟨4*M+1,hp,?_,(diagonal hp h3).mpr hf⟩
      have hj : J((4*M+1:ℕ) | 4*M+1) = J(0 | 4*M+1) := by
        apply jacobiSym.mod_left'
        exact_mod_cast (show (4*M+1)%(4*M+1)=0%(4*M+1) by simp)
      rw [hj,jacobiSym.zero_left hp.one_lt]
      decide
    obtain ⟨q,hq,hj,h⟩ := of_tight ht
    exact ⟨q,hq,by omega,h⟩
  · rintro ⟨_,_,_,h⟩
    exact h.sol hp (by omega)

theorem conjecture_iff :
    Conjecture ↔ ∀ M : ℕ, (4*M+1).Prime → Mordell (4*M+1) → Hit (4*M+1) := by
  rw [conjecture_iff_primes]
  constructor
  · exact fun h M hp hm => (exact hp (by simp [Mordell] at hm;omega)).mp (h _ hp)
  · intro h p hp
    by_cases hm : Mordell p
    · obtain ⟨M,rfl⟩ : ∃ M, p=4*M+1 := ⟨p/4, by simp [Mordell] at hm;omega⟩
      exact (exact hp (by simp [Mordell] at hm;omega)).mpr (h M hp hm)
    exact sol_of_not_mordell hp hm

end ESC.FreeRow
