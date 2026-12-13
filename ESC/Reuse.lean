module

public import ESC.Exchange

@[expose] public section

/-! Uniform obstruction to repairing a missing power by multiplying the row. -/
namespace ESC.Reuse

/-- An auxiliary mark p+4=s*v cannot give a bounded direct pair at any
positive multiple of j, including every forward shift of at most B rows. -/
theorem blocked {p s v j B : ℕ} (eq : p+4=s*v) (hj : s+1=4*j) (hj4 : ¬4∣j)
    (hv : 2*B<v) (hs : ((1+4*B)*v+4)*B<s)
    {t c x y : ℕ} (ht : 0<t) (hc : c≤B) (hy : 0<y) (hxB : x≤B) (hyB : y≤B)
    (hd : x*y∣t*j+c) : ¬4*(t*j+c)-1∣x+p*y := by
  intro h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  change x*y∣(r+1)*j+c at hd
  let S := (r+1)*s+r+4*c
  have hS : 4*((r+1)*j+c) = S+1 := by unfold S; symm; linear_combination (r+1)*hj
  change 4*((r+1)*j+c)-1∣x+p*y at h
  rw [hS,Nat.add_sub_cancel] at h
  have e : (r+1)*p+(4*(r+1)+(r+4*c)*v) = S*v := by unfold S; linear_combination (r+1)*eq
  have he : (r+1)*x ≡ (4*(r+1)+(r+4*c)*v)*y [MOD S] := by
    apply Nat.ModEq.add_right_cancel' ((r+1)*p*y)
    rw [show (r+1)*x+(r+1)*p*y=(r+1)*(x+p*y) by ring,
      show (4*(r+1)+(r+4*c)*v)*y+(r+1)*p*y=S*v*y by rw [←e]; ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.dvd_mul_right S v) _)).symm
  have hr : (r+1)*((1+4*B)*v+4)*B < S := by
    rw [mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (by omega)) (by unfold S; omega)
  have h1 : 4*(r+1)+(r+4*c)*v ≤ (r+1)*((1+4*B)*v+4) := by
    nlinarith [Nat.mul_le_mul_right v (show r+4*c ≤ (r+1)*(1+4*B) by nlinarith)]
  have h2 : r+1 ≤ (r+1)*((1+4*B)*v+4) := Nat.le_mul_of_pos_right _ (by omega)
  have heq := he.eq_of_lt_of_lt ((Nat.mul_le_mul h2 hxB).trans_lt hr)
    ((Nat.mul_le_mul h1 hyB).trans_lt hr)
  by_cases hz : r+4*c=0
  · obtain ⟨rfl,rfl⟩ : r=0 ∧ c=0 := by omega
    simp only [zero_add,one_mul,mul_one,mul_zero,zero_mul,add_zero] at heq hd
    exact hj4 ((dvd_mul_of_dvd_left (show 4∣x from ⟨y,heq⟩) y).trans hd)
  · have ht' := Nat.mul_lt_mul_of_pos_left hv (show 0<r+4*c by omega)
    have hr' := Nat.mul_le_mul_right B (show r+1≤2*(r+4*c) by omega)
    have hy' := Nat.le_mul_of_pos_right (4*(r+1)+(r+4*c)*v) hy
    have hx' := Nat.mul_le_mul_left (r+1) hxB
    linarith only [ht',hr',hy',hx',heq]

/-- Even a single missing factor 2 allows arbitrarily large primes for which
every direct pair on every multiple or shift up to B has a factor above B. -/
theorem unbounded (B N : ℕ) :
    ∃ p j s : ℕ, p.Prime ∧ N<p ∧ p%840=1 ∧ s+1=4*j ∧ j%4=2 ∧
      19≤s ∧ s<p ∧ s∣p+4 ∧ 16∣s+p ∧ Sol p ∧
      ∀ t c x y : ℕ, 0<t → c≤B → 0<x → 0<y → x*y∣t*j+c → 4*(t*j+c)-1∣x+p*y → B<x ∨ B<y := by
  let v := 1680*B+11
  let R := 1680*535*B+5881
  have hv : 2*B<v := by unfold v; omega
  have hv' : 11≤v := by unfold v; omega
  have hd : v∣R+4 := ⟨535, by unfold R v; ring⟩
  have hR : R%1680=841 := by unfold R; omega
  have hc : R.Coprime 1680 := by
    rw [Nat.coprime_comm,Nat.Coprime,Nat.gcd_rec,hR]
    decide
  have hc' : R.Coprime v :=
    (Nat.coprime_self_add_right.mpr (hc.of_dvd_right (show 4∣1680 by decide))).of_dvd_right hd
  obtain ⟨p,hN,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq
    (N+v*(((1+4*B)*v+4)*B)+v*100) (show 1680*v≠0 by positivity) (hc.mul_right hc')
  have hpR : p%1680=R%1680 := he.of_dvd (Nat.dvd_mul_right ..)
  have hd' := (((he.of_dvd (Nat.dvd_mul_left v 1680)).add_right 4).dvd_iff (dvd_refl v)).mpr hd
  obtain ⟨s,hs⟩ := hd'
  have hsB : ((1+4*B)*v+4)*B<s := Nat.lt_of_mul_lt_mul_left (a:=v) (by omega)
  have hsp : 100<s := Nat.lt_of_mul_lt_mul_left (a:=v) (by rw [←hs]; omega)
  have hslt : s<p := by have := Nat.mul_le_mul_right s hv'; omega
  have hs16 : s%16=7 := by
    have h : (v*s)%16=13 := by rw [←hs]; omega
    rw [Nat.mul_mod,show v%16=11 by unfold v; omega] at h
    omega
  let j := (s+1)/4
  have hj : s+1=4*j := by unfold j; omega
  have hj' : j%4=2 := by omega
  have hsd : s∣p+4 := ⟨v,by rw [hs,mul_comm]⟩
  refine ⟨p,j,s,hp,by omega,by omega,hj,hj',by omega,hslt,hsd,by omega,?_,?_⟩
  · exact sol_of_sieve_divisor hp.pos (show 0<4 by decide) (show 0<1 by decide)
      (dvd_refl p) (show s∣1*p+4 by simpa using hsd) (by omega)
  · intro t c x y ht hc _ hy hxy h
    by_contra! hh
    exact blocked (by rw [hs,mul_comm]) hj (by omega) hv hsB ht hc hy hh.1 hh.2 hxy h

end ESC.Reuse
