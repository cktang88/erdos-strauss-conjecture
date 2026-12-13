module

public import ESC.Character

@[expose] public section

/-! A completely multiplicative sign respecting reflections is a character
on the positive representatives. No periodicity is assumed. -/
namespace ESC.SignStrategy

open scoped NumberTheorySymbols

variable {p x y N : ℕ} {f : ℕ → ℤ}

private theorem regular (hp : p.Prime) (hx : 0 < x) (hxp : x < p)
    (hy : 0 < y) (hyp : y < p) : 0 < x*y%p := by
  apply Nat.pos_of_ne_zero
  intro h
  exact (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h)).elim
    (Nat.not_dvd_of_pos_of_lt hx hxp) (Nat.not_dvd_of_pos_of_lt hy hyp)

/-- For p=ky+r compare xr with -k(xy mod p). Induct first on x and then on y. -/
theorem mul_mod (hp : p.Prime) (hm : ∀ x y : ℕ, f (x*y) = f x * f y)
    (hz : ∀ x, 0 < x → x < p → f x ≠ 0)
    (hr : ∀ x, 0 < x → x < p → f (p-x) = f x)
    (hx : 0 < x) (hxp : x < p) (hy : 0 < y) (hyp : y < p) :
    f (x*y%p) = f x * f y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    induction y using Nat.strong_induction_on with
    | ind y jh =>
      by_cases h : x*y < p
      · rw [Nat.mod_eq_of_lt h,hm]
      have hc := regular hp hx hxp hy hyp
      have hgt : p < x*y := by
        have : x*y ≠ p := by intro e; simp [e] at hc
        omega
      let c := x*y%p
      let k := p/y
      let r := p%y
      have hcp : c < p := Nat.mod_lt _ hp.pos
      have hk : 0 < k := Nat.div_pos hyp.le hy
      have hkx : k < x := (Nat.div_lt_iff_lt_mul hy).mpr hgt
      have hry : r < y := Nat.mod_lt _ hy
      have hr0 : 0 < r := by
        apply Nat.pos_of_ne_zero
        intro h0
        rcases hp.eq_one_or_self_of_dvd y (Nat.dvd_of_mod_eq_zero h0) with hy1|hy1
        · rw [hy1,mul_one] at hgt
          omega
        omega
      have hR := regular hp hx hxp hr0 (hry.trans hyp)
      have hS := regular hp hk (hkx.trans hxp) hc hcp
      have hR' := Nat.mod_lt (x*r) hp.pos
      have hS' := Nat.mod_lt (k*c) hp.pos
      have he : r+y*k=p := Nat.mod_add_div p y
      have hd : p ∣ (x*r)%p+(k*c)%p := by
        apply Nat.modEq_zero_iff_dvd.mp
        calc
          _ ≡ x*r+k*c [MOD p] := (Nat.mod_modEq ..).add (Nat.mod_modEq ..)
          _ ≡ x*r+k*(x*y) [MOD p] := ((Nat.mod_modEq ..).mul_left k).add_left _
          _ = x*p := by linear_combination x*he
          _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left ..)
      have he' := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      have hf : f ((k*c)%p)= f ((x*r)%p) := by
        rw [show (k*c)%p=p-((x*r)%p) by omega]
        exact hr _ hR hR'
      rw [ih k hkx hk (hkx.trans hxp) hc hcp,jh r hry hr0 (hry.trans hyp)] at hf
      have hfr : f r = f (y*k) := by
        rw [show y*k=p-r by omega]
        exact (hr _ hr0 (hry.trans hyp)).symm
      apply mul_left_cancel₀ (hz _ hk (hkx.trans hxp))
      change f k * f c = _
      rw [hf,hfr,hm]
      ring

private theorem nonzero (hs : ∀ n, 0 < n → n < p → f n * f n = 1) :
    ∀ n, 0 < n → n < p → f n ≠ 0 := by
  intro n hn hnp he
  have := hs n hn hnp
  simp [he] at this

/-- The sign of the positive representative of a nonzero square is one. -/
theorem residue_one (hp : p.Prime) (hm : ∀ x y : ℕ, f (x*y) = f x * f y)
    (hs : ∀ n, 0 < n → n < p → f n * f n = 1)
    (hr : ∀ x, 0 < x → x < p → f (p-x) = f x)
    (h : J(x | p) = 1) : f (x%p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have hx : (x : ZMod p) ≠ 0 := by
    intro h0
    have he := (legendreSym.eq_zero_iff p x).mpr (by simpa using h0)
    omega
  obtain ⟨z,hz⟩ := (legendreSym.eq_one_iff' p hx).mp h
  have hz0 : 0 < z.val := ZMod.val_pos.mpr (by intro e; simp [hz,e] at hx)
  have he : x%p = z.val*z.val%p := by
    rw [← ZMod.val_natCast,← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,hz]
  rw [he,mul_mod hp hm (nonzero hs) hr hz0 z.val_lt hz0 z.val_lt]
  exact hs _ hz0 z.val_lt

/-- Specifying a single negative label determines all signs below p.
The label need not be the least nonresidue. -/
theorem character (hp : p.Prime) (hm : ∀ x y : ℕ, f (x*y) = f x * f y)
    (hs : ∀ n, 0 < n → n < p → f n * f n = 1)
    (hr : ∀ x, 0 < x → x < p → f (p-x) = f x)
    (hN : 0 < N) (hNp : N < p) (hneg : f N = -1)
    (hx : 0 < x) (hxp : x < p) : f x = J(x | p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hj : ∀ y : ℕ, 0 < y → y < p → J(y | p) ≠ 0 := by
    intro y hy hyp h
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_zero_iff,Int.cast_natCast,
      ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt hy hyp h
  have hJ : J(N | p) = -1 := by
    rcases jacobiSym.trichotomy N p with h|h|h
    · exact (hj _ hN hNp h).elim
    · have := residue_one hp hm hs hr (x:=N) h
      rw [Nat.mod_eq_of_lt hNp,hneg] at this
      contradiction
    exact h
  rcases jacobiSym.trichotomy x p with h|h|h
  · exact (hj _ hx hxp h).elim
  · rw [h]
    simpa [Nat.mod_eq_of_lt hxp] using residue_one hp hm hs hr (x:=x) h
  have h1 := residue_one hp hm hs hr (x:=N*x)
    (by rw [Nat.cast_mul,jacobiSym.mul_left,hJ,h]; decide)
  rw [mul_mod hp hm (nonzero hs) hr hN hNp hx hxp,hneg,neg_one_mul] at h1
  omega

end ESC.SignStrategy
