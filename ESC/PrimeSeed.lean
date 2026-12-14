module

public import ESC.SplitPrime

@[expose] public section

/-! Supply a small prime of negative character splitting the prescribed determinant.
The descent uses the other diagonal directly, including the case p divides the root. -/
namespace ESC.PrimeSeed

open scoped NumberTheorySymbols Classical

variable {p L q x D : ℕ}

def Seed (p L q : ℕ) : Prop :=
  q.Prime ∧ J(q | p) = -1 ∧ ∃ c : ℕ, q ∣ p*L+c^2

private theorem start (hp : p.Prime) (ho : p%4=1) (hL : 0 < L) (hlt : L < p) :
    ∃ q, Seed p L q := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have hn : z ≠ 0 := by intro h; rw [h] at hz; exact hz ⟨0,by simp⟩
  have hcp : p.Coprime (4*L) := by
    exact Nat.Coprime.mul_right (by rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,ho];simp)
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hL hlt))
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hcp z.val (4*L-1)
  have hb' : 4*L ∣ a+1 := by
    have hv := hb.add_right 1
    rw [show 4*L-1+1=4*L by omega] at hv
    exact (hv.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hc : a.Coprime (p*(4*L)) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have : p ∣ z.val := Nat.modEq_zero_iff_dvd.mp (ha.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      exact hn (by simpa using (ZMod.natCast_eq_zero_iff ..).mpr this)
    · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)).of_dvd_right hb'
  obtain ⟨Q,hbig,hQ,hm⟩ := Nat.forall_exists_prime_gt_and_modEq p
    (by have := hp.pos;positivity) hc
  let : Fact Q.Prime := ⟨hQ⟩
  have hQ' : 4*L ∣ Q+1 :=
    (((hm.of_dvd (Nat.dvd_mul_left ..)).add_right 1).dvd_iff (dvd_refl _)).mpr hb'
  have h4 : Q%4=3 := by have := (dvd_mul_right 4 L).trans hQ';omega
  have hneg : J(Q | p) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff']
    rwa [show (Q:ZMod p)=z by
      rw [← ZMod.natCast_zmod_val z]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr ((hm.of_dvd (Nat.dvd_mul_right ..)).trans ha)]
  have hj : legendreSym Q (-((p*L:ℕ):ℤ)) = 1 := by
    have hodd : Odd Q := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ hodd,ZMod.χ₄_nat_three_mod_four h4,
      Nat.cast_mul,jacobiSym.mul_left,jacobi_of_neg_one hL hQ',
      jacobiSym.quadratic_reciprocity_one_mod_four ho hodd,hneg]
    decide
  have hzq : (↑(-((p*L:ℕ):ℤ)):ZMod Q) ≠ 0 := by
    simp only [Int.cast_neg,Int.cast_natCast,neg_ne_zero]
    intro h
    exact (hQ.not_dvd_mul (Nat.not_dvd_of_pos_of_lt hp.pos hbig)
      (Nat.not_dvd_of_pos_of_lt hL (hlt.trans hbig))) ((ZMod.natCast_eq_zero_iff ..).mp h)
  obtain ⟨x,hx⟩ := (legendreSym.eq_one_iff _ hzq).mp hj
  refine ⟨Q,hQ,hneg,x.val,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  simp only [Int.cast_neg,Int.cast_natCast] at hx
  simp [pow_two,← hx]

theorem centered (h : Seed p L q) : ∃ c : ℕ, 2*c ≤ q ∧ q ∣ p*L+c^2 := by
  obtain ⟨hq,_,y,hy⟩ := h
  have hv : (y%q:ℕ) ≡ y [MOD q] := Nat.mod_mod ..
  have hh := Nat.modEq_zero_iff_dvd.mpr hy
  have hu := Nat.mod_lt y hq.pos
  by_cases hlt : 2*(y%q) ≤ q
  · exact ⟨y%q,hlt,Nat.modEq_zero_iff_dvd.mp (((hv.pow 2).add_left _).trans hh)⟩
  refine ⟨q-y%q,by omega,Nat.modEq_zero_iff_dvd.mp ?_⟩
  have he : (q-y%q)^2 ≡ (y%q)^2 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hu.le]
    simp
  exact (((he.trans (hv.pow 2)).add_left _).trans hh)

/-- A centered root gives another diagonal. Even when p divides this diagonal
we can extract a negative prime from its quotient by p if L has positive sign. -/
theorem other (hp : p.Prime) (hl : J(L | p) = 1) (hq : J(q | p) = -1)
    (hd : 0 < D) (he : p*L+x^2=q*D) :
    ∃ r : ℕ, Seed p L r ∧ r ∣ D := by
  have aux {m : ℕ} (hm : m ∣ D) (hj : J((q*m : ℕ) | p) = 1) :
      ∃ r : ℕ, Seed p L r ∧ r ∣ D := by
    rw [Nat.cast_mul,jacobiSym.mul_left,hq] at hj
    obtain ⟨r,hr,hdiv,hneg⟩ := GlobalII.negative_prime (Nat.pos_of_dvd_of_pos hm hd)
      (show J(m | p) = -1 by omega)
    exact ⟨r,⟨hr,hneg,x,by rw [he];exact dvd_mul_of_dvd_right (hdiv.trans hm) _⟩,hdiv.trans hm⟩
  by_cases h : p ∣ x
  · obtain ⟨t,rfl⟩ := h
    have hco : p.Coprime q := by
      rw [Nat.coprime_comm,Nat.Coprime,←Int.gcd_natCast_natCast]
      by_contra bad
      have := jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero,bad⟩
      omega
    have hpd : p ∣ D := hco.dvd_of_dvd_mul_left
      (by rw [←he]; exact dvd_add (dvd_mul_right ..) (dvd_pow (dvd_mul_right ..) (by decide)))
    obtain ⟨m,rfl⟩ := hpd
    apply aux (dvd_mul_left m p)
    have eq : q*m=L+p*t^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      linear_combination 0*he - he
    rw [eq,←hl]
    apply jacobiSym.mod_left'
    push_cast
    simp
  · apply aux (dvd_refl D)
    rw [←he]
    have hc : (x:ℤ).gcd p = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (hp.coprime_iff_not_dvd.mpr h).symm
    rw [←jacobiSym.sq_one' hc]
    apply jacobiSym.mod_left'
    push_cast
    simp

/-- Every prescribed length below p has a seed. Only the first existence
argument needs Dirichlet. The descent itself is on positive integers. -/
theorem supply (hp : p.Prime) (ho : p%4=1) (hL : 0 < L) (hlt : L < p) :
    ∃ q, Seed p L q ∧ 3*q^2 ≤ 4*p*L := by
  rcases jacobiSym.eq_one_or_neg_one (show (L:ℤ).gcd p = 1 by
    rw [Int.gcd_natCast_natCast];exact (Nat.coprime_of_lt_prime hL.ne' hlt hp).symm) with hl|hl
  · have h := start hp ho hL hlt
    let q := Nat.find h
    have hs : Seed p L q := Nat.find_spec h
    obtain ⟨x,hx,D,he⟩ := centered hs
    have hd := Nat.pos_of_mul_pos_left (show 0 < q*D by rw [←he];have := hp.pos;positivity)
    obtain ⟨r,hr,hdiv⟩ := other hp hl hs.2.1 hd he
    have hle : q ≤ D := le_trans (Nat.find_min' h hr) (Nat.le_of_dvd hd hdiv)
    exact ⟨q,hs,by nlinarith only [he,Nat.pow_le_pow_left hx 2,Nat.mul_le_mul_left q hle]⟩
  · obtain ⟨q,hq,hd,hj⟩ := GlobalII.negative_prime hL hl
    have h := Nat.le_of_dvd hL hd
    exact ⟨q,⟨hq,hj,0,by simpa using dvd_mul_of_dvd_right hd p⟩,
      by nlinarith [Nat.mul_le_mul (h.trans hlt.le) h]⟩

end ESC.PrimeSeed
