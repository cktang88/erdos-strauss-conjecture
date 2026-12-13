module

public import ESC.ReservePrime

@[expose] public section

/-! A negative offset with two positive-character divisors.
The offset can exceed the original prime. -/
namespace ESC.NegativeOffset
open scoped NumberTheorySymbols

variable {p u a s b d : ℕ}

def Target (p : ℕ) : Prop :=
  ∃ t K x y : ℕ, p+t = 4*K ∧ J(t | p) = -1 ∧
    x ∣ K ∧ y ∣ K ∧ J(x | p) = 1 ∧ J(y | p) = 1 ∧ t ∣ x+p*y

private theorem orient (hm : p%4=1)
    (h : s*b=a*p+u) (hd : s+p=4*u*a*d)
    (hab : J(a | p)*J(b | p) = -1) (he : J(a | p) = J(u | p)) :
    Target p := by
  have es : J(s | p)*J(b | p) = J(u | p) := by
    rw [← jacobiSym.mul_left, ← Nat.cast_mul, h]
    apply jacobiSym.mod_left'
    apply Int.natCast_modEq_iff.mpr
    simp
  have cases : J(a | p) = 1 ∨ J(a | p) = -1 := by
    rcases jacobiSym.trichotomy a p with ha|ha|ha <;>
      rw [ha] at hab <;> norm_num at hab <;> omega
  have hs : J(s | p) = -1 := by
    have hh := congrArg (J(a | p) * ·) es
    rw [mul_left_comm,hab,← he] at hh
    rcases cases with ha|ha <;> rw [ha] at hh <;> norm_num at hh <;> omega
  have hrow : p+s=4*(u*a*d) := by rw [add_comm,hd]; ring
  have hv : s ∣ u+p*a := ⟨b,by rw [h];ring⟩
  rcases cases with ha|ha
  · exact ⟨s,u*a*d,u,a,hrow,hs,⟨a*d,by ring⟩,⟨u*d,by ring⟩,he.symm.trans ha,ha,hv⟩
  have hj : J((4*(u*a*d) : ℕ) | p) = J(s | p) := by
    rw [← hrow]
    apply jacobiSym.mod_left'
    apply Int.natCast_modEq_iff.mpr
    simp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.mul_left,
    jacobiSym.at_four (Nat.odd_iff.mpr (by omega)),← he,ha,hs] at hj
  norm_num at hj
  refine ⟨s,u*a*d,u*d,a*d,hrow,hs,⟨a,by ring⟩,⟨u,by ring⟩,?_,?_,?_⟩
  · rw [Nat.cast_mul,jacobiSym.mul_left,← he,ha,hj]; norm_num
  · rw [Nat.cast_mul,jacobiSym.mul_left,ha,hj]; norm_num
  · rw [← mul_assoc,← add_mul]
    exact dvd_mul_of_dvd_left hv _

theorem sol_iff (hp : p.Prime) (hr : ThirdResidual p) (hn : ¬ QuickII (p/4)) :
    Sol p ↔ Target p := by
  constructor
  · intro h
    obtain ⟨u,a,s,hu,ha,_,hb,_,hs,hlt,⟨b,hv⟩,⟨d,hd⟩⟩ :=
      (sol_iff_short_pair hp hr hn).mp h
    have hl : u < p := by have := Nat.le_mul_of_pos_right (22*u) ha; omega
    have hm : p%4=1 := by have := hr.mod_eight; omega
    have hJ := ReservePrime.signs hp hm hu hl (by omega) hlt hv.symm hd
    by_cases e : J(a | p) = J(u | p)
    · exact orient hm hv.symm hd hJ e
    obtain ⟨t,ht,ht'⟩ := ReservePrime.swap ha hu hv.symm hd
    apply orient hm ht ht' ((mul_comm ..).trans hJ)
    let : NeZero p := ⟨hp.ne_zero⟩
    have hu' : J(u | p) ≠ 0 := by
      intro hz
      have hh := jacobiSym.eq_zero_iff_not_coprime.mp hz
      rw [Int.gcd_natCast_natCast] at hh
      exact hh (Nat.coprime_of_lt_prime hu.ne' hl hp).symm
    rcases jacobiSym.trichotomy a p with ha|ha|ha <;>
      rw [ha] at hJ <;> norm_num at hJ <;>
      rcases jacobiSym.trichotomy u p with hh|hh|hh <;> omega
  rintro ⟨t,K,x,y,hk,_,hx,hy,_,_,ht⟩
  exact (atOffset_of_pair hp.pos hk (hx.trans (Nat.dvd_mul_left K p))
    (Nat.mul_dvd_mul_left p hy) ht).sol

theorem conjecture_iff : Conjecture ↔
    ∀ p, p.Prime → FourthResidual p → ¬ QuickII (p/4) → Sparse p → Target p := by
  rw [conjecture_iff_pointwise]
  unfold Pointwise
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hr =>
    forall_congr' fun hn => forall_congr' fun _ =>
    ((sol_iff_short_pair hp hr.1 hn).symm.trans (sol_iff hp hr.1 hn))

/-- At 19, 7 has inverse -p. Both divisors have positive character. -/
theorem example1129 : Target 1129 := by
  exact ⟨19,287,1,7,by decide,by norm_num,by decide,by decide,
    by norm_num,by norm_num,by decide⟩

/-- Two positive-character divisors can have a negative common factor.
Here the orientation takes the long offset. -/
theorem example2521 : Target 2521 := by
  exact ⟨205467,51997,319,4727,by decide,by norm_num,by decide,by decide,
    by norm_num,by norm_num,by decide⟩

end ESC.NegativeOffset
