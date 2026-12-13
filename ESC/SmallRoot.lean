module

public import ESC.Unitary
public import ESC.SmallK

@[expose] public section

/-! Small reciprocal roots under simultaneous failure of the two simpler tests. -/

namespace ESC.SmallRoot

variable {p t a d v : ℕ}

/-- Roots of the reciprocal congruence supply two opposite factors. -/
theorem opposite (hr : Leaves.Root p t a d) (he : p*t+1 = 4*d*a*v) :
    t ∣ a+v := (Unitary.root_iff he).mp hr.congruence

/-- These four restrictions hold for any reciprocal root, including those
at composite offsets. They use the divisors av, d, da and dv respectively. -/
theorem avoid (h : Leaves.Core p) (hr : Leaves.Root p t a d) (hk : 4*d*a ∣ p*t+1) :
    ¬ a^2 ≡ 1 [MOD t] ∧ ¬ 4*a^2 ≡ 1 [MOD t] ∧
    ¬ 4*a ≡ 1 [MOD t] ∧ ¬ t ∣ 4*a+1 := by
  obtain ⟨v,he⟩ := hk
  have hm := h.mordell
  have ho : p%4 = 1 := by simp [Mordell] at hm; omega
  have ban (z : ℕ) (hd : 4*z ∣ p*t+1) : ¬ t ∣ z+1 := by
    intro hz
    exact h.noOne (One.Rows.hit (U:=0) (R:=0) (T:=t+1) h.prime ho
      (.inr (.inr ⟨t,z,hr.residue,by omega,by rwa [mul_comm t],hz⟩)))
  have ht := hr.congruence
  refine ⟨?_,?_,?_,?_⟩
  · intro hh
    apply ban (a*v) ⟨d,by rw [he];ring⟩
    apply ((hh.add_left (a*v)).dvd_iff (dvd_refl _)).mp
    rw [show a*v+a^2 = a*(a+v) by ring]
    exact dvd_mul_of_dvd_right (opposite hr he) _
  · intro hh
    apply ban d ⟨a*v,by rw [he];ring⟩
    have hc := (hh.mul_left d).add_right 1
    rw [mul_one, show d*(4*a^2)=4*d*a^2 by ring] at hc
    exact (hc.dvd_iff (dvd_refl _)).mp ht
  · intro hh
    apply ban (d*a) ⟨v,by rw [he];ring⟩
    have hc := (hh.mul_left (d*a)).add_right 1
    rw [mul_one, show d*a*(4*a)=4*d*a^2 by ring] at hc
    exact (hc.dvd_iff (dvd_refl _)).mp ht
  · intro hh
    apply ban (d*v) ⟨a,by rw [he];ring⟩
    have hh' := dvd_mul_of_dvd_left hh (d*v)
    rw [show (4*a+1)*(d*v)=p*t+(d*v+1) by linarith only [he]] at hh'
    exact (Nat.dvd_add_right (Nat.dvd_mul_left _ _)).mp hh'

theorem table (hr : Leaves.Root p 11 a d) (h : Leaves.Core p)
    (hk : 4*d*a ∣ p*11+1) :
    (d%11=2 ∧ (a%11=2 ∨ a%11=9)) ∨ (d%11=6 ∧ (a%11=4 ∨ a%11=7)) := by
  obtain ⟨h1,h2,h3,h4⟩ := avoid h hr hk
  have H : ∀ x y : Fin 11, (4*y.val*x.val^2+1)%11=0 →
      x.val^2%11≠1 → (4*x.val^2)%11≠1 → (4*x.val)%11≠1 → (4*x.val+1)%11≠0 →
      (y.val=2 ∧ (x.val=2 ∨ x.val=9)) ∨ (y.val=6 ∧ (x.val=4 ∨ x.val=7)) := by decide
  have ha := Nat.mod_modEq a 11
  have hd := Nat.mod_modEq d 11
  have hq := ((hd.mul_left 4).mul (ha.pow 2)).add_right 1
  refine H ⟨a%11,Nat.mod_lt _ (by decide)⟩ ⟨d%11,Nat.mod_lt _ (by decide)⟩ ?_ ?_ ?_ ?_ ?_
  · exact Nat.dvd_iff_mod_eq_zero.mp ((hq.dvd_iff (dvd_refl 11)).mpr hr.congruence)
  · exact fun e => h1 ((ha.pow 2).symm.trans (show (a%11)^2 ≡ 1 [MOD 11] from e))
  · exact fun e => h2 (((ha.pow 2).mul_left 4).symm.trans (show 4*(a%11)^2 ≡ 1 [MOD 11] from e))
  · exact fun e => h3 ((ha.mul_left 4).symm.trans (show 4*(a%11) ≡ 1 [MOD 11] from e))
  · exact fun e => h4 ((((ha.mul_left 4).add_right 1).dvd_iff (dvd_refl 11)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr e))

theorem bound (h : Leaves.Core p) (hr : Leaves.Root p t a d) (hk : 4*d*a ∣ p*t+1) :
    19 ≤ t ∨ (t=11 ∧ p%5=1 ∧ a%11 ∈ [2,4,7,9]) := by
  by_cases ht : 19 ≤ t
  · exact Or.inl ht
  have hd : 4*d ∣ p*t+1 := (Nat.dvd_mul_right _ a).trans hk
  obtain ⟨q,hq,hqd,hj⟩ := GlobalII.negative_prime (by have := hr.lower; omega : 0 < d) hr.sign
  have he := SmallK.exceptional h.prime h.mordell h.noOne (t:=t)
    (by have := hr.residue; omega) hq ((Nat.mul_dvd_mul_left 4 hqd).trans hd) hj
  obtain ⟨rfl,hq11⟩ := he
  have hp5 : p%5=1 ∨ p%5=4 := by have hm := h.mordell; simp [Mordell] at hm; omega
  have hp : p%5 = 1 := by
    rcases hp5 with hh|hh
    · exact hh
    have hq' := (Nat.mul_dvd_mul_left 4 hqd).trans hd
    have hf := SmallK.joint_five h.prime h.mordell h.noOne h.noII hh (q:=q)
      (.inr ((Nat.dvd_div_iff_mul_dvd ((Nat.dvd_mul_right 4 q).trans hq')).mpr hq'))
    simp at hf
    omega
  refine .inr ⟨rfl,hp,?_⟩
  have := table hr h hk
  simp; omega

/-- Two independent tests on the same factorization. The prime and the
divisor need not consume disjoint occurrences of prime factors. -/
def Pattern (p : ℕ) : Prop :=
  (∃ q : ℕ, q.Prime ∧ (q%11=2 ∨ q%11=6) ∧ q ∣ (p*11+1)/4) ∧
  (∃ x : ℕ, x%11=4 ∧ x ∣ (p*11+1)/4)

theorem pattern (h : Leaves.Core p) (hr : Leaves.Root p 11 a d)
    (hk : 4*d*a ∣ p*11+1) : Pattern p := by
  have hd : 4*d ∣ p*11+1 := (Nat.dvd_mul_right _ a).trans hk
  obtain ⟨q,hq,hqd,hj⟩ := GlobalII.negative_prime (by have := hr.lower; omega : 0 < d) hr.sign
  have hq' := (Nat.mul_dvd_mul_left 4 hqd).trans hd
  have hq11 := (SmallK.exceptional h.prime h.mordell h.noOne (t:=11)
    (by decide) hq hq' hj).2
  refine ⟨⟨q,hq,hq11,(Nat.dvd_div_iff_mul_dvd ((Nat.dvd_mul_right 4 q).trans hq')).mpr hq'⟩,?_⟩
  have cases := table hr h hk
  obtain ⟨v,he⟩ := hk
  have hv := opposite hr he
  rw [show (p*11+1)/4=d*a*v by rw [he,mul_assoc 4,mul_assoc 4,Nat.mul_div_cancel_left _ (by decide),mul_assoc]]
  rcases cases with ⟨hd,ha|ha⟩|⟨hd,ha|ha⟩
  · exact ⟨d*a,by rw [Nat.mul_mod,hd,ha],Nat.dvd_mul_right _ _⟩
  · have hv' : v%11=2 := by omega
    exact ⟨d*v,by rw [Nat.mul_mod,hd,hv'],a,by ring⟩
  · exact ⟨a,ha,d*v,by ring⟩
  · exact ⟨v,by omega,Nat.dvd_mul_left _ _⟩

/-- A pattern gives a solution at reciprocal offset 11. -/
theorem Pattern.opposite (ho : p%4=1) (hP : Pattern p) : Unitary.Opposite p 11 := by
  obtain ⟨⟨q,hq,hr,hd⟩,x,hx,y,he⟩ := hP
  have hxy : p*11+1=4*x*y := by rw [mul_assoc,← he];omega
  have hy : y%11=9 := by
    have hres : (4*(x*y))%11 = 1 := by rw [←mul_assoc,← hxy];omega
    rw [Nat.mul_mod, Nat.mul_mod x,hx] at hres
    omega
  have go (u v d : ℕ) (hv : 4*u*v*d = p*11+1) (ht : 11 ∣ u+v) :
      Unitary.Opposite p 11 := ⟨u,d,v,by rw [← hv];ring,ht⟩
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with ⟨z,hz⟩|⟨z,hz⟩
  · rcases hr with h2|h6
    · exact go q y z (by rw [hxy,hz];ring) (by omega)
    · exact go 1 (q*y) z (by rw [hxy,hz];ring) (by
        have : (q*y)%11=10 := by rw [Nat.mul_mod,h6,hy]
        omega)
  · have hrz : q%11*(z%11)%11=9 := by rw [← Nat.mul_mod,← hz,hy]
    rcases hr with h2|h6
    · rw [h2] at hrz
      exact go 1 z (x*q) (by rw [hxy,hz];ring) (by omega)
    · rw [h6] at hrz
      exact go x z q (by rw [hxy,hz];ring) (by omega)

theorem Pattern.solve (hp : p.Prime) (ho : p%4=1) (hP : Pattern p) : Sol p := by
  obtain ⟨a,d,v,he,hv⟩ := hP.opposite ho
  exact Windows.sol (S:=0) (E:=12) (B:=0) (C:=0) hp
    (.inr (.inl ⟨11,a,v,d,by decide,by decide,by rw [he];ring,hv⟩))

theorem iff_pattern (h : Leaves.Core p) (hn : ¬ Leaves.First p) :
    Unitary.HitAt p 11 ↔ Pattern p := by
  constructor
  · rintro ⟨a,d,v,hr,_,_,he⟩
    exact pattern h hr ⟨v,he⟩
  · intro hP
    have hm := h.mordell
    exact (Unitary.iff_opposite h hn).mpr (hP.opposite (by simp [Mordell] at hm;omega))

theorem Pattern.sol (h : Leaves.Core p) (hP : Pattern p) : Sol p := by
  have hm := h.mordell
  exact Pattern.solve h.prime (by simp [Mordell] at hm;omega) hP

end ESC.SmallRoot
