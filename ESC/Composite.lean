module

public import ESC.Lift

@[expose] public section

/-! # Sharing two terms with an input divisible by four -/

namespace ESC.Composite

open scoped NumberTheorySymbols

def Opposite (e K : ℕ) : Prop := ∃ a b : ℕ, a ∣ K ∧ b ∣ K ∧ e ∣ a+b

/-- For each divisor of N² there is at most one possible e. -/
def Test (p N : ℕ) : Prop :=
  ∃ h e : ℕ, h ∣ N^2 ∧ 4*(h+N*e) = p*e+1 ∧ Opposite e (h+N*e)

private theorem two {e K : ℕ} (hK : 0 < K) (hc : e.Coprime K) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ e*y*z = K*(y+z)) ↔ Opposite e K := by
  constructor
  · rintro ⟨y,z,_,hz,he⟩
    have le : K ≤ e*y := by
      apply Nat.le_of_mul_le_mul_right _ hz
      rw [he,mul_add]
      exact Nat.le_add_left _ _
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    have dz : d*z = K*y := by
      rw [hd, add_mul, mul_add, add_comm] at he
      exact Nat.add_right_cancel he
    have hdiv : d ∣ K*K := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right d K)).mpr
      exact ⟨e*z, by rw [← add_mul, ← hd]; rw [show d*(e*z) = e*(d*z) by ring,dz]; ring⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hdiv
    have hcv := hc.of_dvd_right hv
    obtain ⟨w,hw⟩ := hv
    refine ⟨u,w,hu,⟨v,hw.trans (mul_comm ..)⟩,hcv.dvd_of_dvd_mul_left ?_⟩
    exact ⟨y, by linarith only [hd,hw]⟩
  · rintro ⟨u,v,hu,hv,⟨m,hm⟩⟩
    have hp := Nat.pos_of_dvd_of_pos hu hK
    obtain ⟨r,hr⟩ := hu
    obtain ⟨s,hs⟩ := hv
    have hrp : 0 < r := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left r u) (hr ▸ hK)
    have hsp : 0 < s := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left s v) (hs ▸ hK)
    have hmp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left m e) (by omega)
    refine ⟨r*m,s*m,Nat.mul_pos hrp hmp,Nat.mul_pos hsp hmp,?_⟩
    calc
      e*(r*m)*(s*m) = (e*m)*(r*s*m) := by ac_rfl
      _ = (u+v)*(r*s*m) := by rw [hm]
      _ = (u*r)*(s*m)+(v*s)*(r*m) := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
      _ = K*(r*m+s*m) := by rw [← hr, ← hs, Nat.mul_add, Nat.add_comm]

private theorem strip {p K y z : ℕ} (hp : 0 < p) :
    Eqn p (p*K) y z ↔ 4*K*y*z = y*z+p*K*(y+z) := by
  unfold Eqn
  constructor
  · intro he
    apply Nat.mul_left_cancel hp
    linarith only [he]
  · intro he
    linarith only [congrArg (p * ·) he]

private theorem split {p K e y z : ℕ} (hp : 0 < p) (he : 4*K = p*e+1) :
    Eqn p (p*K) y z ↔ e*y*z = K*(y+z) := by
  rw [strip hp]
  constructor
  · intro ht
    apply Nat.mul_left_cancel hp
    linarith only [ht,congrArg (fun t => t*y*z) he]
  · intro ht
    linarith only [congrArg (p * ·) ht,congrArg (fun t => t*y*z) he]

private theorem reduced {p K e : ℕ} (he : 4*K = p*e+1) : e.Coprime K := by
  have hc : (p*e).Coprime (4*K) := by rw [he]; simp
  exact (hc.of_dvd_left (Nat.dvd_mul_left e p)).of_dvd_right (Nat.dvd_mul_left K 4)

/-- Construct both decompositions directly from the arithmetic data. -/
theorem of_test {p N : ℕ} (hp : 0 < p) (hN : 0 < N) (ht : Test p N) :
    Lift.Shared (4*N) p := by
  obtain ⟨h,e,hd,he,ho⟩ := ht
  let K := h+N*e
  have hk : K = h+N*e := rfl
  have hK : 0 < K := by unfold K; omega
  have hx : h ∣ N*K := by
    rw [hk,mul_add]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (by rw [←mul_assoc, ←sq]; exact dvd_mul_of_dvd_left hd _)
  obtain ⟨x,hx⟩ := hx
  have xp : 0 < x := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left x h) (hx ▸ Nat.mul_pos hN hK)
  obtain ⟨y,z,hy,hz,hr⟩ := (two hK (reduced he)).mpr ho
  refine ⟨x,p*K,y,z,xp,Nat.mul_pos hp hK,hy,hz,?_,(split hp he).mpr hr⟩
  unfold Eqn
  apply Nat.mul_left_cancel hK
  linarith only [congrArg (fun t => t*y*z) hx,congrArg (fun t => t*x*y*z) hk,
    congrArg (fun t => N*x*t) hr]

private theorem force_multiple {p N x X : ℕ}
    (hp : p.Prime) (hN : 0 < N) (hlt : 4*N < p) (hx : 0 < x) (hX : 0 < X)
    (hd : p*N*X = (p-4*N)*x*X + p*N*x) : p ∣ X := by
  let g := p-4*N
  have hpg := Nat.coprime_of_lt_prime (show g ≠ 0 by unfold g; omega)
    (show g < p by unfold g; omega) hp
  have hpX : p ∣ g*(x*X) := by
    rw [← mul_assoc]
    apply (Nat.dvd_add_iff_left (show p ∣ p*N*x from dvd_mul_of_dvd_left
      (Nat.dvd_mul_right p N) x)).mpr
    rw [←hd]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_right p N) X
  rcases hp.dvd_mul.mp (hpg.dvd_of_dvd_mul_left hpX) with hx'|hX'
  · obtain ⟨u,rfl⟩ := hx'
    have hu : 0 < u := Nat.pos_of_mul_pos_left hx
    have rel : N*X = g*u*X + p*N*u := by
      apply Nat.mul_left_cancel hp.pos
      unfold g
      linarith only [hd]
    have lt : g*u < N := by
      apply (Nat.mul_lt_mul_right hX).mp
      rw [rel]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hp.pos hN) hu)
    have hc := Nat.coprime_of_lt_prime (show N-g*u ≠ 0 by omega)
      (show N-g*u < p by omega) hp
    apply hc.dvd_of_dvd_mul_left
    exact ⟨N*u,by linarith only [rel,congrArg (· * X) (Nat.sub_add_cancel lt.le)]⟩
  · exact hX'

private theorem force_divisor {p N K y z : ℕ}
    (hp : p.Prime) (hN : 0 < N) (hlt : 4*N < p)
    (hK : 0 < K) (hy : 0 < y) (hz : 0 < z) (ep : Eqn p (p*K) y z)
    (hd : ((p-4*N)*K+N) ∣ p*N*N) : p ∣ (p-4*N)*K+N := by
  let g := p-4*N
  let C := g*K+N
  by_contra bad
  have hN2 : C ∣ N*N := (hp.coprime_iff_not_dvd.mpr bad).symm.dvd_of_dvd_mul_left
    (by rw [←mul_assoc]; exact hd)
  have hc : g.Coprime N := ((Nat.coprime_sub_self_left hlt.le).mpr
    (Nat.coprime_of_lt_prime (by omega) hlt hp)).of_dvd_right (Nat.dvd_mul_left N 4)
  have hc' := ((hc.mul_right hc).of_dvd_right hN2).symm
  have hK2 : C ∣ K*K := by
    apply (hc'.mul_right hc').dvd_of_dvd_mul_left
    have he : (g*g)*(K*K)+C*N = C*(g*K)+N*N := by unfold C; ring
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right C N)).mpr
    rw [he]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) hN2
  let s := 4*K-1
  have hs : s+1 = 4*K := by unfold s; omega
  have hpmod : p+g*s = 4*C := by
    unfold C g
    linarith only [congrArg ((p-4*N) * ·) hs, Nat.sub_add_cancel hlt.le]
  have hj : J(p | s) = J(((4*C:ℕ):ℤ) | s) := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show p ≡ 4*C [MOD s] by rw [←hpmod]; simp [Nat.ModEq])
  have good (d : ℕ) (hdv : d ∣ K) : J(d | s) = 1 := jacobi_of_neg_one
    (Nat.pos_of_dvd_of_pos hdv hK) (by rw [hs]; exact Nat.mul_dvd_mul_left 4 hdv)
  obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hK2
  rw [←huv,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,
    jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),Nat.cast_mul,jacobiSym.mul_left,
    good u hu,good v hv,one_mul,one_mul] at hj
  apply Lift.impossible hp hK hy hz hs hj
  linarith only [(strip hp.pos).mp ep,congrArg (fun t => t*y*z) hs]

/-- Exact characterization for all smaller inputs divisible by four. -/
theorem shared_iff {p N : ℕ} (hp : p.Prime) (hN : 0 < N) (hlt : 4*N < p) :
    Lift.Shared (4*N) p ↔ Test p N := by
  refine ⟨?_,of_test hp.pos hN⟩
  rintro ⟨x,X,y,z,hx,hX,hy,hz,eq,ep⟩
  let g := p-4*N
  have hg : g+4*N = p := Nat.sub_add_cancel hlt.le
  have hd : p*N*X = g*x*X + p*N*x := by
    unfold Eqn at eq ep
    apply Nat.mul_right_cancel (Nat.mul_pos hy hz)
    linarith only [congrArg (fun t => p*X*t) eq,congrArg (fun t => N*x*t) ep,
      congrArg (fun t => x*X*y*z*t) hg]
  obtain ⟨K,rfl⟩ := force_multiple hp hN hlt hx hX hd
  have hK := Nat.pos_of_mul_pos_left hX
  let C := g*K+N
  have rel : p*N*K = x*C := by
    unfold C
    apply Nat.mul_left_cancel hp.pos
    linarith only [hd]
  have hdv : C ∣ p*N*N := by
    apply (Nat.dvd_add_iff_left (show C ∣ g*(p*N*K) by
      rw [rel]; exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _)).mpr
    exact ⟨p*N, by unfold C; ring⟩
  have hpc : p ∣ C := force_divisor hp hN hlt hK hy hz ep hdv
  obtain ⟨h,hh⟩ := hpc
  have hhN : h ∣ N^2 := by
    rw [hh,mul_assoc] at hdv
    rw [sq]
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdv
  let s := 4*K-1
  have hs : s+1 = 4*K := by unfold s; omega
  have hpmod : p+g*s = 4*C := by
    unfold C
    linarith only [congrArg (g * ·) hs,hg]
  have hpg := Nat.coprime_of_lt_prime (show g ≠ 0 by unfold g; omega)
    (show g < p by unfold g; omega) hp
  have hps : p ∣ s := by
    apply hpg.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_right (dvd_refl p)).mpr
    rw [hpmod,hh]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
  obtain ⟨e,he⟩ := hps
  have h4K : 4*K = p*e+1 := by omega
  have hk : K = h+N*e := by
    apply Nat.mul_left_cancel hp.pos
    unfold C at hh
    linarith only [hh,congrArg (N * ·) h4K,congrArg (· * K) hg]
  refine ⟨h,e,hhN,by rw [←hk]; exact h4K,?_⟩
  rw [←hk]
  exact (two hK (reduced h4K)).mp ⟨y,z,hy,hz,(split hp.pos h4K).mp ep⟩

/-- At q = 3M+1 the changed denominator is forced, even if q is composite. -/
theorem rigid {M p q x X y z : ℕ} (he : Even M) (hp : p.Prime)
    (h : p = 4*M+1) (k : q = 3*M+1) (hx : 0 < x) (hX : 0 < X)
    (hy : 0 < y) (hz : 0 < z) (eq : Eqn q x y z) (ep : Eqn p X y z) :
    x = q ∧ X = p*q := by
  have hM : 2 ≤ M := by have := hp.two_le; obtain ⟨m,hm⟩ := he; omega
  let D := 4*M
  have hpD : p = D+1 := h
  have qD : q < D := by unfold D; omega
  have hq : 0 < q := by omega
  have key : p*q*X = D*x*X+p*q*x := by
    apply Nat.mul_right_cancel (Nat.mul_pos hy hz)
    unfold Eqn at eq ep
    have gap : D+4*q = 4*p := by unfold D; omega
    linarith only [congrArg (fun t => p*X*t) eq,congrArg (fun t => q*x*t) ep,
      congrArg (fun t => t*x*X*y*z) gap]
  have lt : D*x < p*q := by
    apply (Nat.mul_lt_mul_right hX).mp
    rw [key]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hp.pos hq) hx)
  have xq : x ≤ q := by
    by_contra! bad
    linarith only [lt,qD,Nat.mul_le_mul_left D bad,congrArg (· * q) hpD]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
  have hX' : d*X = p*q*x := by
    rw [hd,add_mul,←hd] at key
    exact Nat.add_left_cancel key
  have hv : d ∣ (p*q)*(p*q) := by
    refine ⟨p*q+D*X,?_⟩
    rw [mul_add,show d*(D*X) = D*(d*X) by ring,hX']
    linarith only [congrArg (· *(p*q)) hd]
  have hpc : d.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hpd
    have hpx : p ∣ x := (Nat.coprime_of_lt_prime (by omega : D ≠ 0) (by omega) hp
      ).dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left hpd).mpr (hd ▸ Nat.dvd_mul_right p q))
    have := Nat.le_of_dvd hx hpx
    omega
  have hqc : D.Coprime q := by
    have h2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr
      (Nat.odd_iff.mpr (by obtain ⟨m,hm⟩ := he; omega))
    have hm : Nat.Coprime (3*M) q := by rw [k]; simp
    exact (h2.mul_left h2).mul_left (hm.of_dvd_left (Nat.dvd_mul_left _ _))
  rw [mul_mul_mul_comm] at hv
  obtain ⟨t,ht⟩ := (hpc.mul_right hpc).dvd_of_dvd_mul_left hv
  have dq : q ≤ d := by
    linarith only [Nat.mul_le_mul_left D xq,hd,congrArg (· * q) hpD]
  have tq : t ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (lt_of_lt_of_le hq dq)
    rw [←ht]
    exact Nat.mul_le_mul_right q dq
  have hdt : D ∣ q-t := by
    apply hqc.dvd_of_dvd_mul_left
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le xq
    have di : d = q+D*i := by
      linarith only [hd,congrArg (· * q) hpD,congrArg (D * ·) hi]
    exact ⟨i*t,by linarith only [congrArg (q * ·) (Nat.sub_add_cancel tq),ht,congrArg (· * t) di]⟩
  have te : t = q := by
    by_contra bad
    have := Nat.le_of_dvd (by omega : 0 < q-t) hdt
    omega
  rw [te] at ht
  have de := Nat.mul_right_cancel hq ht
  have xe : x = q := by
    apply Nat.mul_left_cancel (by omega : 0 < D)
    linarith only [hd,de,congrArg (· * q) hpD]
  refine ⟨xe,Nat.mul_left_cancel hq ?_⟩
  rw [←de,xe] at hX'
  exact hX'.trans (mul_comm ..)

/-- Full criterion for q = 3M+1, with no prescribed denominator. -/
theorem three_iff {M : ℕ} (he : Even M) (hp : Nat.Prime (4*M+1)) :
    Lift.Shared (3*M+1) (4*M+1) ↔ ∃ d : ℕ, d ∣ 3*M+1 ∧ d%3 = 2 := by
  let q := 3*M+1
  let p := 4*M+1
  have hk : 4*q = p*3+1 := by unfold q p; omega
  have hq : 0 < q := by unfold q; omega
  have hc := reduced hk
  constructor
  · rintro ⟨x,X,y,z,hx,hX,hy,hz,eq,ep⟩
    obtain ⟨rfl,rfl⟩ := rigid he hp rfl rfl hx hX hy hz eq ep
    obtain ⟨a,b,ha,hb,hab⟩ := (two hq hc).mp
      ⟨y,z,hy,hz,(split hp.pos hk).mp ep⟩
    have good (d : ℕ) (hd : d ∣ q) : d%3 ≠ 0 := by
      intro h
      have hv := (Nat.dvd_of_mod_eq_zero h).trans hd
      unfold q at hv
      omega
    by_cases h : a%3 = 2
    · exact ⟨a,ha,h⟩
    · exact ⟨b,hb,by have := good a ha; have := good b hb; omega⟩
  · rintro ⟨d,hd,hm⟩
    obtain ⟨y,z,hy,hz,hr⟩ := (two hq hc).mpr ⟨1,d,one_dvd _,hd,by omega⟩
    refine ⟨q,p*q,y,z,hq,Nat.mul_pos hp.pos hq,hy,hz,?_,(split hp.pos hk).mpr hr⟩
    change Eqn q q y z
    have hs := (strip (K := 1) (y := y) (z := z) hq).mpr (by linarith only [hr])
    simpa using hs

/-- Here 8 divides M² but not M. -/
theorem shared_16267729 : Lift.Shared (4*4066932) 16267729 := by
  apply of_test (by decide) (by decide)
  exact ⟨8,31,by decide,by decide,389,14,by decide,by decide,by decide⟩

end ESC.Composite
