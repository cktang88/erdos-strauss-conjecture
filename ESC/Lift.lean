module

public import ESC.Remaining

@[expose] public section

/-! # Changing the input while retaining two unit fractions -/

namespace ESC.Lift

open scoped NumberTheorySymbols

/-- The denominators y,z stay fixed when the input changes from q to p. -/
def Shared (q p : ℕ) : Prop :=
  ∃ x X y z : ℕ, 0 < x ∧ 0 < X ∧ 0 < y ∧ 0 < z ∧ Eqn q x y z ∧ Eqn p X y z

private theorem residual {n x y z : ℕ} (e : Eqn n x y z) :
    4*x*y*z = n*y*z + n*x*(y+z) := by unfold Eqn at e; rw [e]; ring

private theorem impossible {a b s y z : ℕ} (ha : a.Prime) (hb : 0 < b)
    (_hy : 0 < y) (hz : 0 < z) (hs : s+1 = 4*b) (hJ : J(a | s) = 1)
    (he : s*y*z = (a*b)*(y+z)) : False := by
  have pos := Nat.mul_pos ha.pos hb
  have good (d : ℕ) (hd : d ∣ a*b) : J(d | s) = 1 := by
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    rw [Nat.cast_mul, jacobiSym.mul_left, jacobi_of_neg_one
      (Nat.pos_of_dvd_of_pos hv hb) (show 4*v ∣ s+1 by rw [hs]; exact Nat.mul_dvd_mul_left 4 hv),
      mul_one]
    rcases (Nat.dvd_prime ha).mp hu with rfl|rfl
    · simp
    · exact hJ
  have le : a*b ≤ s*y := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [he, mul_add]
    exact Nat.le_add_left _ _
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have dz : d*z = a*b*y := by
    rw [hd, add_mul, mul_add, add_comm] at he
    exact Nat.add_right_cancel he
  have hdiv : d ∣ (a*b)*(a*b) := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right d (a*b))).mpr
    exact ⟨s*z, by rw [← add_mul, ← hd]; rw [show d*(s*z) = s*(d*z) by ring,dz]; ring⟩
  have neg : J(d | s) = J(-((a*b:ℕ):ℤ) | s) := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -((a*b:ℕ):ℤ)-d = -(((a*b:ℕ):ℤ)+d) by ring, dvd_neg]
    exact_mod_cast (show s ∣ a*b+d from ⟨y, hd.symm⟩)
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hdiv
  rw [Nat.cast_mul u, jacobiSym.mul_left,good _ hu,good _ hv,
    jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),good _ (dvd_refl _),
    ZMod.χ₄_nat_three_mod_four (by omega : s%4 = 3)] at neg
  contradiction

private theorem coprime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ho : Odd q) :
    p.Coprime (4*(p-q)) ∧ q.Coprime (4*(p-q)) := by
  have hc := (Nat.coprime_primes hp hq).mpr hlt.ne'
  have po := Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by have := hq.two_le; omega) hp
  have qo := Nat.coprime_of_lt_prime (by decide : 2 ≠ 0)
    (show 2 < q by have := hq.two_le; have := Nat.odd_iff.mp ho; omega) hq
  exact ⟨(po.mul_right po).mul_right ((Nat.coprime_self_sub_right hlt.le).mpr hc),
    (qo.mul_right qo).mul_right ((Nat.coprime_sub_self_left hlt.le).mpr hc).symm⟩

private theorem only_unit {p q x y z d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ho : Odd q) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eq : Eqn q x y z) (hd : p*q = 4*(p-q)*x+d)
    (hdv : d ∣ (p*q)*(p*q)) : d = 1 := by
  have hg := Nat.sub_add_cancel hlt.le
  have gap := Nat.sub_pos_of_lt hlt
  have hl : d < p*q := by
    rw [hd]
    exact Nat.lt_add_of_pos_left (by positivity)
  have cases : d = 1 ∨ d = p ∨ d = q ∨ d = q*q := by
    rw [mul_mul_mul_comm, ← sq, ← sq] at hdv
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hdv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    have hpq := Nat.mul_le_mul_left p hlt.le
    have hq1 := hq.one_lt
    have hq2 := Nat.le_mul_of_pos_right q hq.pos
    have hp2 := Nat.le_mul_of_pos_right (p*p) hq.pos
    have hp3 := Nat.le_mul_of_pos_right (p*p) (Nat.mul_pos hq.pos hq.pos)
    have hp4 := Nat.mul_le_mul_left p hq2
    interval_cases i <;> interval_cases j <;> simp [sq] at hl ⊢ <;> omega
  obtain ⟨cp,cq⟩ := coprime_gap hp hq hlt ho
  have hq' := hq.pos
  have hp' := hp.pos
  rcases cases with h|h|h|h
  · exact h
  · subst d
    have dvd : p ∣ x := cp.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_refl _)).mpr (hd ▸ Nat.dvd_mul_right p q))
    obtain ⟨h,rfl⟩ := dvd
    have hpos := Nat.pos_of_mul_pos_left hx
    have rel : q = 4*(p-q)*h+1 := Nat.mul_left_cancel hp.pos (by rw [hd]; ring)
    let s := 4*(q*h)-1
    have hs : s+1 = 4*(q*h) := by unfold s; have := Nat.mul_pos hq' hpos; omega
    have he : q*q = p+(p-q)*s := by
      linarith only [hg,congrArg (q * ·) rel,congrArg ((p-q)* ·) hs]
    have hJ : J(p | s) = 1 := by
      have hj : J(p | s) = J(((q*q:ℕ):ℤ) | s) := by
        apply jacobiSym.mod_left'
        exact_mod_cast (show p ≡ q*q [MOD s] by rw [he]; simp [Nat.ModEq])
      have hqj := jacobi_of_neg_one hq' (show 4*q ∣ s+1 from ⟨h,by rw [hs]; ring⟩)
      rw [hj,Nat.cast_mul,jacobiSym.mul_left,hqj]; decide
    exfalso
    apply impossible hp (Nat.mul_pos hq' hpos) hy hz hs hJ
    have e : 4*(p*h) = q+s := by
      linarith only [rel,hs,congrArg (· *h) hg]
    linarith only [residual eq, congrArg (fun a => a*y*z) e]
  · subst d
    have dvd : q ∣ x := cq.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_refl _)).mpr (hd ▸ Nat.dvd_mul_left q p))
    obtain ⟨h,rfl⟩ := dvd
    have hpos := Nat.pos_of_mul_pos_left hx
    have rel : p = 4*(p-q)*h+1 := Nat.mul_left_cancel hq.pos (by rw [mul_comm q p,hd]; ring)
    let s := 4*h-1
    have hs : s+1 = 4*h := by unfold s; omega
    have he : q = 1+(p-q)*s := by linarith only [hg,rel,congrArg ((p-q)* ·) hs]
    have hJ : J(q | s) = 1 := by
      rw [← jacobiSym.one_left s]
      apply jacobiSym.mod_left'
      exact_mod_cast (show q ≡ 1 [MOD s] by rw [he]; simp [Nat.ModEq])
    exfalso
    apply impossible hq hpos hy hz hs hJ
    apply Nat.mul_left_cancel hq.pos
    linarith only [residual eq, congrArg (fun a => q*a*y*z) hs]
  · subst d
    have h : q = 4*x := Nat.mul_left_cancel (Nat.sub_pos_of_lt hlt)
      (by linarith only [hd,congrArg (· *q) hg])
    have := Nat.odd_iff.mp ho
    omega

private theorem difference {p q x X y z : ℕ} (hlt : q < p)
    (hy : 0 < y) (hz : 0 < z) (eq : Eqn q x y z) (ep : Eqn p X y z) :
    p*q*X = 4*(p-q)*x*X+p*q*x := by
  apply Nat.mul_right_cancel (Nat.mul_pos hy hz)
  linarith only [congrArg (fun t => p*X*t) (residual eq),
    congrArg (fun t => q*x*t) (residual ep),
    congrArg (fun t => 4*x*X*y*z*t) (Nat.sub_add_cancel hlt.le)]

/-- Two shared fractions force the only surviving factor to equal one. -/
theorem rigid {p q x X y z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ho : Odd q) (hx : 0 < x) (hX : 0 < X)
    (hy : 0 < y) (hz : 0 < z) (eq : Eqn q x y z) (ep : Eqn p X y z) :
    p*q = 4*(p-q)*x+1 ∧ X = p*q*x := by
  let D := 4*(p-q)
  have key : p*q*X = D*x*X+p*q*x := difference hlt hy hz eq ep
  have le : D*x ≤ p*q := by
    apply Nat.le_of_mul_le_mul_right _ hX
    rw [key]; exact Nat.le_add_right _ _
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have hX' : d*X = p*q*x := by
    calc
      _ = p*q*X-D*x*X := by rw [hd,add_mul]; omega
      _ = _ := by rw [key]; omega
  have hv : d ∣ (p*q)*(p*q) := by
    refine ⟨p*q+D*X,?_⟩
    rw [mul_add,show d*(D*X) = D*(d*X) by ring,hX']
    linarith only [congrArg (· *(p*q)) hd]
  obtain rfl := only_unit hp hq hlt ho hx hy hz eq hd hv
  exact ⟨hd,by simpa using hX'⟩

/-- The smaller prime has the same residue modulo 4. The quotient of
p²−1 by the gap is odd, fixing the full 2-part of the gap. -/
theorem gap_constraint {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ho : Odd q) (h : Shared q p) :
    p%4 = q%4 ∧ (p-q) ∣ p^2-1 ∧ ¬ 2*(p-q) ∣ p^2-1 := by
  obtain ⟨x,X,y,z,hx,hX,hy,hz,eq,ep⟩ := h
  obtain ⟨hd,_⟩ := rigid hp hq hlt ho hx hX hy hz eq ep
  have h2 := hq.two_le
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo := Nat.odd_iff.mp ho
  have hmod : (p%4)*(q%4)%4 = 1 := by
    rw [← Nat.mul_mod,hd,mul_assoc]; omega
  have he : p^2-1 = (p-q)*(4*x+p) := by
    apply Nat.sub_eq_of_eq_add
    linarith only [hd,congrArg (p * ·) (Nat.sub_add_cancel hlt.le)]
  refine ⟨?_,⟨_,he⟩,?_⟩
  · rcases (by omega : p%4 = 1 ∨ p%4 = 3) with h|h <;> rw [h] at hmod <;> omega
  · rw [he,mul_comm 2,mul_dvd_mul_iff_left (Nat.sub_pos_of_lt hlt).ne']
    omega

/-- A source prime smaller than this square-root threshold cannot work.
Equality requires the first offset at q. -/
theorem source_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ho : Odd q) (hm : p%4 = 1) (h : Shared q p) :
    3*(p-q)+1 ≤ q^2 := by
  have hq4 := (gap_constraint hp hq hlt ho h).1
  obtain ⟨x,X,y,z,hx,hX,hy,hz,eq,ep⟩ := h
  have hd := (rigid hp hq hlt ho hx hX hy hz eq ep).1
  have le := ((completes_iff_pair hq.pos hx).mp ⟨y,z,hy,hz,eq⟩).1
  have h3 : q+3 ≤ 4*x := by omega
  linarith only [hd,Nat.mul_le_mul_left (p-q) h3,congrArg (· * q) (Nat.sub_add_cancel hlt.le)]

/-- Arbitrarily long windows of smaller odd primes fail to lift this way,
even at solvable inputs in the hardest Mordell class. -/
theorem unbounded_gap (B N : ℕ) :
    ∃ p, p.Prime ∧ N < p ∧ p%840 = 1 ∧ Sol p ∧
      ∀ q, q.Prime → Odd q → q < p → p-q ≤ B → ¬ Shared q p := by
  obtain ⟨p,hp,hN,h840,hm,hs,_⟩ := unbounded_sieve_parameters B N
  refine ⟨p,hp,hN,h840,hs,?_⟩
  intro q hq ho hlt hb h
  apply (gap_constraint hp hq hlt ho h).2.2
  have hd : 2*(p-q) ∣ 840*B.factorial :=
    Nat.mul_dvd_mul (by decide) (Nat.dvd_factorial (Nat.sub_pos_of_lt hlt) hb)
  apply (Nat.modEq_iff_dvd' (by have := hp.pos; exact Nat.one_le_pow 2 _ this)).mp
  simpa using ((hm.of_dvd hd).pow 2).symm

theorem shared_example :
    Nat.Prime 1481 ∧ Nat.Prime 732601 ∧ Shared 1481 732601 ∧
      3*(732601-1481)+1 = (1481:ℕ)^2 := by
  refine ⟨by norm_num,by norm_num,?_,by decide⟩
  exact ⟨371,402528352051,271428794,183274,by decide,by decide,by decide,by decide,
    by unfold Eqn; decide,by unfold Eqn; decide⟩

/-- No solution at a smaller prime can be lifted to 1201 by changing just
one denominator, although 1201 has an explicit solution. -/
theorem isolated_1201 :
    Nat.Prime 1201 ∧ Sol 1201 ∧ ∀ q, q.Prime → q < 1201 → ¬ Shared q 1201 := by
  have hp : Nat.Prime 1201 := by norm_num
  refine ⟨hp,⟨306,15980,172727820,by decide,by decide,by decide,by unfold Eqn; decide⟩,?_⟩
  rintro q hq hlt ⟨x,X,y,z,hx,hX,hy,hz,eq,ep⟩
  rcases hq.eq_two_or_odd' with rfl|ho
  · have h := difference hlt hy hz eq ep
    have hle := Nat.le_mul_of_pos_left X hx
    linarith
  obtain ⟨hd,_⟩ := rigid hp hq hlt ho hx hX hy hz eq ep
  have tab : ∀ i : Fin 1201, 0 < i.val →
      4*(1201-i.val) ∣ 1201*i.val-1 → i.val = 1105 ∨ i.val = 721 := by
    decide +kernel
  have hv : 4*(1201-q) ∣ 1201*q-1 := ⟨x, by omega⟩
  have e : q = 1105 ∨ q = 721 := tab ⟨q,hlt⟩ hq.pos hv
  rcases e with rfl | rfl <;> norm_num at hq

end ESC.Lift
