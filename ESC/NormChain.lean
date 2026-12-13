module

public import ESC.NormDivisor

@[expose] public section

/-! Divisibility among target divisors of the norm. -/

namespace ESC.NormChain

open Leaves

variable {p d u s w x y r k : ℕ}

def Target (p d u s : ℕ) : Prop :=
  s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p

theorem Target.sol (hs : Target p d u s) (hp : 0 < p) (hd : 0 < d)
    (hu : 0 < u) (hc : p.Coprime (4*d*u)) : Sol p := by
  obtain ⟨⟨w,hw⟩,hs⟩ := hs
  obtain ⟨v,hv⟩ := NormDivisor.complement hc hw.symm hs
  obtain ⟨a,ha⟩ := hs
  have ha' := Nat.pos_of_mul_pos_left (show 0 < 4*d*u*a by omega)
  apply sol_of_sieve_divisor (s:=s) hp hu ha' (dvd_refl p)
  · refine ⟨v, Nat.eq_of_mul_eq_mul_left (show 0 < 4*d*u by positivity) ?_⟩
    linarith only [congrArg (s * ·) hv,congrArg (p * ·) ha,hw]
  · exact ⟨d,by rw [ha]; ring⟩

/-- If the fixed branch fails, the reciprocal offset is at least four
below the smaller factor. No primitivity of the encoded pair is needed. -/
theorem gap (h : Core p) (hn : ¬ First p) (hd : 0 < d) (hu : 0 < u)
    (hc : p.Coprime (4*d*u)) (he : s*w = p^2+4*d*u^2)
    (hs : 4*d*u ∣ s+p) (hl : s < w) :
    s+w+2*p+4*(4*d*u^2) ≤ 4*d*u^2*s := by
  obtain ⟨v,hv⟩ := NormDivisor.complement hc he hs
  have hs4 : 4 ∣ s+p := dvd_trans ⟨d*u,by ring⟩ hs
  obtain ⟨a,ha⟩ := hs
  obtain ⟨t,ht,hsum⟩ := NormDivisor.decode hc hd hu he ha hv
  have hp4 : p%4 = 1 := by have := h.mordell; simp [Mordell] at this; omega
  have ht4 : t%4 = 3 := by
    have hh : 4 ∣ p*t+1 := ⟨d*a*v, by rw [ht];ring⟩
    have hp : (p*t)%4 = 3 := by omega
    rw [Nat.mul_mod,hp4] at hp
    omega
  have hav : a < v := Nat.lt_of_mul_lt_mul_left (show 4*d*u*a < 4*d*u*v by omega)
  have hr := (Unitary.ordered_root h ht4 hav ht ⟨u,hsum⟩).resolve_left hn
  have hst : t*s = 4*d*a^2+1 := by
    linarith only [congrArg (t * ·) ha,congrArg (4*d*a * ·) hsum,ht]
  have hlt : t < s := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    linarith only [hr.short,hst]
  have hl4 : t+4 ≤ s := by omega
  linarith only [Nat.mul_le_mul_left (4*d*u^2) hl4, ha,hv,
    congrArg (4*d*u * ·) hsum]

/-- A proper divisibility step between two targets has quotient 1 modulo
the full modulus. This uses only the residues and coprimality. -/
theorem step (hc : p.Coprime (4*d*u)) (hs : 4*d*u ∣ s+p)
    (hr : 1 < r) (hx : 4*d*u ∣ s*r+p) : ∃ k, 0 < k ∧ r = 4*d*u*k+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hr.le
  have hj : 4*d*u ∣ j := by
    apply hc.symm.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_right hx).mp
    convert dvd_mul_of_dvd_left hs (j+1) using 1
    ring
  obtain ⟨k,hk⟩ := hj
  exact ⟨k,Nat.pos_of_mul_pos_left (show 0 < 4*d*u*k by omega),by omega⟩

private theorem small_ratio (h : Core p) (hn : ¬ First p) (hd : 0 < d) (hu : 0 < u)
    (hc : p.Coprime (4*d*u)) (he : s*(w*r) = p^2+4*d*u^2)
    (hs : 4*d*u ∣ s+p) (hl : s ≤ w) (hr : 1 < r) : r+1 < 4*d*u^2 := by
  have hp := h.prime.pos
  have hs' := Nat.pos_of_mul_pos_right (show 0 < s*(w*r) by rw [he]; positivity)
  have hl' : s < w*r := by
    have := Nat.mul_lt_mul_of_pos_left hr hs'
    have := Nat.mul_le_mul_right r hl
    omega
  have hb := gap h hn hd hu hc he hs hl'
  apply Nat.lt_of_mul_lt_mul_right (a:=s)
  linarith only [hb, Nat.mul_le_mul_right r hl,hp, Nat.zero_le (4*d*u^2)]

theorem Target.ratio (hx : Target p d u (s*r)) (hs : 4*d*u ∣ s+p) (hr : 1 < r)
    (h : Core p) (hn : ¬ First p) (hd : 0 < d) (hu : 0 < u)
    (hc : p.Coprime (4*d*u)) : r+1 < 4*d*u^2 := by
  obtain ⟨⟨w,hw⟩,hx⟩ := hx
  rcases le_total s w with hl|hl
  · apply small_ratio h hn hd hu hc _ hs hl hr
    rw [hw]; ring
  · have hw' := NormDivisor.complement hc hw.symm hx
    exact small_ratio h hn hd hu hc (by rw [hw,mul_comm w]) hw' hl hr

/-- All comparable targets have quotient 1 + 4du k for 0 < k < u. -/
theorem Target.index (hx : Target p d u (s*r)) (hs : 4*d*u ∣ s+p) (hr : 1 < r)
    (h : Core p) (hn : ¬ First p) (hd : 0 < d) (hu : 0 < u)
    (hc : p.Coprime (4*d*u)) : ∃ k, 0 < k ∧ k < u ∧ r = 4*d*u*k+1 := by
  obtain ⟨k,hk,he⟩ := step hc hs hr hx.2
  refine ⟨k,hk,?_,he⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=4*d*u)
  linarith only [he,hx.ratio hs hr h hn hd hu hc]

/-- The quotient also divides a quadratic expression involving the smaller
index. The added term avoids natural-number subtraction. -/
theorem Target.remainder (hx : Target p d u (s*r)) (he : r = 4*d*u*k+1) :
    (k*p^2)%r = u%r := by
  have hr : r ∣ k*(p^2+4*d*u^2) :=
    dvd_mul_of_dvd_right ((Nat.dvd_mul_left ..).trans hx.1) _
  have eq : k*p^2+r*u = u+k*(p^2+4*d*u^2) := by rw [he]; ring
  have := congrArg (· % r) eq
  rwa [Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_zero_of_dvd hr,
    Nat.add_zero, Nat.mod_mod] at this

/-- A finite obstruction to comparable targets, for every u. -/
theorem first_of_exclusion (h : Core p) (hd : 0 < d) (hu : 0 < u)
    (hc : p.Coprime (4*d*u)) (hx : Target p d u x) (hs : 4*d*u ∣ s+p)
    (hdiv : s ∣ x) (hlt : s < x)
    (hex : ∀ k, 0 < k → k < u → (k*p^2)%(4*d*u*k+1) ≠ u%(4*d*u*k+1)) :
    First p := by
  obtain ⟨r,rfl⟩ := hdiv
  have hr : 1 < r := Nat.lt_of_mul_lt_mul_left (a:=s) (by simpa only [mul_one])
  by_contra hn
  obtain ⟨k,hk,hl,he⟩ := hx.index hs hr h hn hd hu hc
  exact hex k hk hl (he ▸ hx.remainder he)

/-- At quotient parameter one, comparable targets already force
the fixed branch. The small target need only be in the right residue. -/
theorem first_of_pair (h : Core p) (hd : 0 < d) (hc : p.Coprime (4*d*1))
    (hx : Target p d 1 x) (hs : 4*d*1 ∣ s+p) (hdiv : s ∣ x) (hlt : s < x) :
    First p := by
  exact first_of_exclusion h hd (by decide) hc hx hs hdiv hlt (by intros;omega)

/-- No three distinct targets form a chain under divisibility, even
for large u. The divisibility of the first two into N follows from the last. -/
theorem first_of_three (h : Core p) (hd : 0 < d) (hu : 0 < u)
    (hc : p.Coprime (4*d*u)) (hy : Target p d u y)
    (hs : 4*d*u ∣ s+p) (hx : 4*d*u ∣ x+p)
    (hsx : s ∣ x) (hxy : x ∣ y) (hl : s < x) (hl' : x < y) : First p := by
  obtain ⟨r,rfl⟩ := hsx
  obtain ⟨z,rfl⟩ := hxy
  have hr : 1 < r := Nat.lt_of_mul_lt_mul_left (a:=s) (by simpa only [mul_one])
  have hz : 1 < z := Nat.lt_of_mul_lt_mul_left (a:=s*r) (by simpa only [mul_one])
  obtain ⟨i,hi,eri⟩ := step hc hs hr hx
  obtain ⟨j,hj,ezj⟩ := step hc hx hz hy.2
  have h₁ : 4*d*u ≤ r := by have := Nat.le_mul_of_pos_right (4*d*u) hi; omega
  have h₂ : u ≤ z := by
    have := Nat.le_mul_of_pos_right (4*d*u) hj
    have := Nat.le_mul_of_pos_left u (show 0 < 4*d by positivity)
    omega
  by_contra hn
  rw [mul_assoc s] at hy
  have hlow := Nat.mul_le_mul h₁ h₂
  have hrz : 1 < r*z := lt_of_lt_of_le hr (Nat.le_mul_of_pos_right r (by omega))
  linarith only [hlow,hy.ratio hs hrz h hn hd hu hc]

private theorem reduce_identity (hx : Target p d 1 x) (hs : r ∣ x)
    (hr : 1 < r) (he : r = 4*d*1*k+1) (h : Core p) (hd : 0 < d)
    (hc : p.Coprime (4*d*1)) : First p := by
  obtain ⟨s,rfl⟩ := hs
  have hp := h.prime.pos
  have hpos := Nat.pos_of_dvd_of_pos hx.1 (by positivity)
  have hl := Nat.mul_lt_mul_of_pos_right hr (Nat.pos_of_mul_pos_left hpos)
  refine first_of_pair h hd hc hx ?_ (Nat.dvd_mul_left ..) (by omega)
  apply (Nat.dvd_add_left (Nat.dvd_mul_right (4*d*1) (k*s))).mp
  rw [show s+p+4*d*1*(k*s) = r*s+p by rw [he];ring]
  exact hx.2

/-- A prime in the identity class of the full norm obstructs the
short reciprocal branch whenever the fixed branch is excluded. -/
theorem first_of_identity_prime (h : Core p) (hd : 0 < d) (hc : p.Coprime (4*d*1))
    (hs : Target p d 1 s) (hr : r.Prime) (he : r = 4*d*1*k+1)
    (hrn : r ∣ p^2+4*d*1^2) : First p := by
  obtain ⟨w,hw⟩ := hs.1
  rw [hw] at hrn
  rcases hr.dvd_mul.mp hrn with hl|hl
  · exact reduce_identity hs hl hr.one_lt he h hd hc
  · have hw' : Target p d 1 w :=
      ⟨⟨s,by rw [hw,mul_comm]⟩, NormDivisor.complement hc hw.symm hs.2⟩
    exact reduce_identity hw' hl hr.one_lt he h hd hc

/-- A strict ratio of 89 at u=2 survives both local offset comparisons.
There is no claim of Core or failure of First at this input. -/
theorem example_pair :
    Target 321268081 11 2 33518791 ∧ Target 321268081 11 2 (33518791*89) ∧
    33518791 + 3079263207 + 2*321268081 + 4*176 ≤ 176*33518791 ∧
    34598463 + 2983172399 + 2*321268081 + 4*176 ≤ 176*34598463 ∧
    Sol 321268081 := by
  have hs : Target 321268081 11 2 33518791 := by unfold Target; decide
  refine ⟨hs, by unfold Target; decide, by decide, by decide, ?_⟩
  exact hs.sol (by decide) (by decide) (by decide) (by decide)

end ESC.NormChain
