module

public import ESC.PairBound
public import ESC.GlobalII
public import ESC.Linear

@[expose] public section

/-! Orient a primitive pair by its two signs. A negative prime factor
can be reserved outside the divisor, for arbitrary u. -/
namespace ESC.ReservePrime
open scoped NumberTheorySymbols

variable {p u a s b d : ℕ}

/-- The two factors can exchange positions without losing the row.
The new offset can exceed p. -/
theorem swap (ha : 0 < a) (hu : 0 < u) (hv : s*b=a*p+u)
    (hd : s+p=4*u*a*d) :
    ∃ t : ℕ, t*a=b*p+u ∧ t+p=4*u*b*d := by
  have h : 4*u*b*d*a=p*a+(b*p+u) := by
    linear_combination hv - b*hd
  have hp : p ≤ 4*u*b*d := Nat.le_of_mul_le_mul_right (by omega : p*a ≤ 4*u*b*d*a) ha
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hp
  rw [ht,add_mul] at h
  exact ⟨t,Nat.add_left_cancel h,(add_comm ..).trans ht.symm⟩

theorem signs (hp : p.Prime) (hm : p%4=1)
    (hu : 0 < u) (hl : u < p) (hs : 0 < s) (hlt : s < p)
    (hv : s*b=a*p+u) (hd : s+p=4*u*a*d) :
    J(a | p) * J(b | p) = -1 := by
  have hd0 := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
  have co := Nat.coprime_of_lt_prime hs.ne' hlt hp
  have cu : s.Coprime u := (Nat.coprime_self_add_right.mpr co.symm).of_dvd_right
    ⟨4*a*d,by rw [hd];ring⟩
  have div : s ∣ 4*a^2*d+1 := by
    apply cu.dvd_of_dvd_mul_left
    exact ⟨a+b,by linarith only [hv,congrArg (· * a) hd]⟩
  obtain ⟨e,he⟩ := div
  have hj := typeI_sign hm hd0 (show 4*d ∣ s+p from ⟨u*a,by rw [hd];ring⟩) he.symm
  have eq : J(((s+p)*b : ℕ) | p) = J(u | p) := by
    apply jacobiSym.mod_left'
    apply Int.natCast_modEq_iff.mpr
    rw [add_mul,hv,show a*p+u+p*b=u+(a+b)*p by ring]
    simp
  rw [hd,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,
    jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),hj] at eq
  let : NeZero p := ⟨hp.ne_zero⟩
  have hu' : J(u | p) ≠ 0 := by
    intro hz
    have hh := jacobiSym.eq_zero_iff_not_coprime.mp hz
    rw [Int.gcd_natCast_natCast] at hh
    exact hh (Nat.coprime_of_lt_prime hu.ne' hl hp).symm
  apply mul_left_cancel₀ hu'
  linear_combination -eq

/-- A reserved prime always comes from the cofactor, with multiplicity. -/
def Target (p : ℕ) : Prop :=
  ∃ u k r t : ℕ, 0 < u ∧ u < p ∧ 0 < k ∧ u.Coprime k ∧ J(k | p)=1 ∧
    r.Prime ∧ J(r | p) = -1 ∧
    ¬ 4*u*k ∣ p-1 ∧ ¬ 4*u*k ∣ p*(k-1)+u ∧
    t*r ∣ k*p+u ∧ 4*u*k ∣ t+p

theorem reserve (hp : p.Prime) (hr : ThirdResidual p) (hn : ¬ QuickII (p/4))
    (hu : 0 < u) (hl : u < p) (ha : 0 < a) (hc : u.Coprime a)
    (hj : J(a | p)=1) (hb : J(b | p) = -1)
    (hv : s*b=a*p+u) (hd : s+p=4*u*a*d) : Target p := by
  have h0 : 0 < s*b := by omega
  obtain ⟨r,hr',hbr,hjr⟩ := GlobalII.negative_prime (Nat.pos_of_mul_pos_left h0) hb
  have avoid (y : ℕ) (hy : y ∣ a*p+u) : ¬ 4*u*a ∣ y+1 := by
    intro hm
    have hm' := hr.1.1
    simp [Mordell] at hm'
    have ep : 4*(p/4)+1=p := by omega
    exact hn (Linear.quick_of_divisor (by rwa [ep]) (by omega) hu ha (by rwa [ep]) hm)
  have hx : 4*u*a ∣ s+p := ⟨d,hd⟩
  refine ⟨u,a,r,s,hu,hl,ha,hc,hj,hr',hjr,?_,?_,by rw [←hv];exact Nat.mul_dvd_mul_left _ hbr,hx⟩
  · intro h
    apply avoid s ⟨b,hv.symm⟩
    have := hp.pos
    exact (Nat.dvd_add_left h).mp (show 4*u*a ∣ s+1+(p-1) by
      rw [show s+1+(p-1)=s+p by omega]; exact hx)
  intro h
  apply avoid b (by rw [←hv];exact Nat.dvd_mul_left ..)
  have cp : p.Coprime s := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hps
    have hu' := (Nat.dvd_add_right (Nat.dvd_mul_left p a)).mp
      (show p ∣ a*p+u by rw [←hv];exact dvd_mul_of_dvd_left hps _)
    exact (Nat.not_dvd_of_pos_of_lt hu hl) hu'
  have co : (4*u*a).Coprime s := (Nat.coprime_self_add_left.mpr cp).of_dvd_left hx
  apply co.dvd_of_dvd_mul_left
  rw [show s*(b+1)=p*(a-1)+u+(s+p) by
    rw [mul_add,mul_one,hv];linear_combination p*(Nat.sub_add_cancel ha).symm]
  exact dvd_add h hx
theorem sol_iff (hp : p.Prime) (hr : ThirdResidual p) (hn : ¬ QuickII (p/4)) :
    Sol p ↔ Target p := by
  constructor
  · intro h
    obtain ⟨u,a,s,hu,ha,hc,hb,_,hs,hlt,⟨b,hv⟩,⟨d,hd⟩⟩ :=
      (sol_iff_short_pair hp hr hn).mp h
    have hl : u < p := by have := Nat.le_mul_of_pos_right (22*u) ha; omega
    have hm := hr.mod_eight
    have hJ := signs hp (by omega) hu hl (by omega) hlt hv.symm hd
    rcases jacobiSym.trichotomy a p with h₁|h₁|h₁ <;>
      rcases jacobiSym.trichotomy b p with h₂|h₂|h₂ <;>
      rw [h₁,h₂] at hJ <;> norm_num at hJ
    all_goals
      first
      | exact reserve hp hr hn hu hl ha hc h₁ h₂ hv.symm hd
      | have hb' : 0 < b := Nat.pos_of_mul_pos_left (show 0 < s*b by omega)
        have hu' : u.Coprime (a*p) :=
          hc.mul_right (Nat.coprime_of_lt_prime hu.ne' hl hp).symm
        have hc' : u.Coprime b := by
          apply Nat.Coprime.of_dvd_right (Nat.dvd_mul_left b s)
          rw [←hv,add_comm,Nat.coprime_self_add_right]
          exact hu'
        obtain ⟨t,ht,hr'⟩ := swap ha hu hv.symm hd
        exact reserve hp hr hn hu hl hb' hc' h₂ h₁ ht hr'
  rintro ⟨u,k,r,t,hu,_,hk,_,_,_,_,_,_,ht,hd⟩
  exact sol_of_sieve_divisor hp.pos hu hk (dvd_refl p) ((Nat.dvd_mul_right t r).trans ht) hd

theorem conjecture_iff : Conjecture ↔
    ∀ p, p.Prime → FourthResidual p → ¬ QuickII (p/4) → Sparse p → Target p := by
  rw [conjecture_iff_pointwise]
  unfold Pointwise
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hr =>
    forall_congr' fun hn => forall_congr' fun _ =>
    ((sol_iff_short_pair hp hr.1 hn).symm.trans (sol_iff hp hr.1 hn))

/-- At the first successful offset 151 in the signed-seed control, the
positive coordinate exceeds p. The factor 61 can be reserved. -/
theorem example8803369 : Target 8803369 := by
  refine ⟨1,28450623,61,513240435551,by decide,by decide,by decide,
    by decide,by norm_num,by norm_num,by norm_num,by decide,by decide,by decide,by decide⟩

end ESC.ReservePrime
