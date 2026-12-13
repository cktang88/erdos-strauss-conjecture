module

public import ESC.Origins
public import ESC.Unitary

@[expose] public section

/-! Decode an unscaled divisor of pm+1 in the class -2 modulo m. -/
namespace ESC.Hinge

open scoped NumberTheorySymbols
open ESC.Unitary Origins

variable {p m A B : ℕ}

/-- The normalized input divides p and cannot be one. -/
theorem source (hp : p.Prime) (hh : Opposite p m) : Source p := by
  obtain ⟨a,d,b,he,hs⟩ := hh
  have hx := Nat.pos_of_mul_pos_right (show 0 < 4*d*a*b by omega)
  have ha := Nat.pos_of_mul_pos_left hx
  have hd := Nat.pos_of_mul_pos_right hx
  have hb := Nat.pos_of_mul_pos_left (show 0 < 4*d*a*b by omega)
  obtain ⟨L,g,e,hL,h⟩ := Origins.normalize ha hb (by omega : 0 < d) he
  have hdv : m ∣ g := by
    rw [← h.canonical,← hL]
    exact Nat.dvd_gcd (by simp) hs
  obtain ⟨k,hk⟩ := hdv
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hs (by omega)
  have hv : L ∣ p := ⟨k,Nat.eq_of_mul_eq_mul_right hm (by rw [hL,hk];ring)⟩
  have hl := (hp.eq_one_or_self_of_dvd L hv).resolve_left (by simpa using h.nonsquare 1)
  exact hl ▸ (show Source L from ⟨g,a,b,d,e,h⟩)

def Small (p m : ℕ) : Prop :=
  ∃ a d b : ℕ, p*m+1=4*d*a*b ∧ m ∣ a+b ∧ (b=1 ∨ b=2)

theorem reflect (he : p*m+1=A*B) (hs : m ∣ A+2) : m ∣ 2*B+1 := by
  apply (Nat.dvd_add_left (Nat.dvd_mul_left m p)).mp
  rw [show 2*B+1+p*m=(A+2)*B by linear_combination he]
  exact dvd_mul_of_dvd_left hs _

theorem split (he : p*m+1=A*B) (hs : m ∣ A+2) (ha : 2 ∣ A) (hb : 2 ∣ B) :
    Small p m := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  have hc : m.Coprime 2 := (show m.Coprime (p*m+1) by simp).of_dvd_right
    ⟨x*(2*y), by rw [he];ring⟩
  exact ⟨x,y,1,by rw [he];ring,hc.dvd_of_dvd_mul_left (by rwa [mul_add,mul_one]),Or.inl rfl⟩

private theorem takeEight (he : p*m+1=A*B) (hs : m ∣ A+2)
    (h : 8 ∣ A ∨ 8 ∣ B) : Small p m := by
  have hr := reflect he hs
  rcases h with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact ⟨2*B,x,1,by rw [he];ring,hr,Or.inl rfl⟩
  · exact ⟨A,y,2,by rw [he];ring,hs,Or.inr rfl⟩

/-- The divisor need not survive division of the whole product by four. -/
theorem eight (he : p*m+1=A*B) (hs : m ∣ A+2) (h : 8 ∣ p*m+1) :
    Small p m := by
  rw [he] at h
  by_cases ha : 2 ∣ A
  · by_cases hb : 2 ∣ B
    · exact split he hs ha hb
    · have hc := Nat.coprime_two_left.mpr (show Odd B from Nat.odd_iff.mpr (by omega))
      exact takeEight he hs (.inl ((show Nat.Coprime 8 B from hc.pow_left 3).dvd_of_dvd_mul_right h))
  · have hc := Nat.coprime_two_left.mpr (show Odd A from Nat.odd_iff.mpr (by omega))
    exact takeEight he hs (.inr ((show Nat.Coprime 8 A from hc.pow_left 3).dvd_of_dvd_mul_left h))

private theorem plus (hp : p%8=1) (hm : m%8=3) (he : p*m+1=A*B)
    (hs : m ∣ A+2) (h : ¬(2 ∣ A ∧ 2 ∣ B)) : J(A | p) = 1 := by
  have hm4 : m%4=3 := by omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hj : J(2 | m) = -1 := by
    rw [jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hx : J(A | m) = 1 := by
    rw [show J(A | m) = J(-2 | m) by
          symm
          apply jacobiSym.mod_left'
          apply Int.modEq_iff_dvd.mpr
          rw [sub_neg_eq_add]
          exact_mod_cast hs,
        jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four hm4,hj]
    norm_num
  have hy (n : ℕ) (hn : 0 < n) (hd : 4*n ∣ p*m+1) (hi : J(n | m) = 1) :
      J(n | p) = 1 := by
    have hu := jacobi_of_neg_one hn hd
    rwa [jacobiSym.mul_right' _ (by omega : p ≠ 0) (by omega : m ≠ 0),hi,mul_one] at hu
  have hw : 4 ∣ A*B := by
    rw [← he]
    have : p*m%8=3 := by rw [Nat.mul_mod,hp,hm]
    omega
  by_cases ha : 2 ∣ A
  · have hc := Nat.coprime_two_left.mpr (show Odd B from Nat.odd_iff.mpr (by omega))
    have ha4 := (show Nat.Coprime 4 B from hc.pow_left 2).dvd_of_dvd_mul_right hw
    have hz (r : ℕ) (hr : r ∣ A*B-1) : J(A | r) * J(B | r) = 1 := by
      rw [← jacobiSym.mul_left,← Nat.cast_mul]
      have hv : 1 ≡ A*B [MOD r] := (Nat.modEq_iff_dvd' (by omega)).mpr hr
      rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hv.symm),Nat.cast_one,jacobiSym.one_left]
    have hb := hz m (by rw [← he];simp)
    rw [hx,one_mul] at hb
    have hbp := hy B (Nat.pos_of_mul_pos_left (show 0 < A*B by omega))
      (by rw [he]; exact Nat.mul_dvd_mul ha4 dvd_rfl) hb
    have := hz p (by rw [← he];simp)
    rwa [hbp,mul_one] at this
  · have hc := Nat.coprime_two_left.mpr (show Odd A from Nat.odd_iff.mpr (by omega))
    have hb4 := (show Nat.Coprime 4 A from hc.pow_left 2).dvd_of_dvd_mul_left hw
    apply hy A (Nat.pos_of_mul_pos_right (show 0 < A*B by omega)) _ hx
    rw [he,mul_comm A]
    exact Nat.mul_dvd_mul hb4 dvd_rfl

/-- Nonresidue divisors with this residue force an actual opposite pair. -/
theorem force (hp : p%8=1) (hm : m%4=3) (he : p*m+1=A*B)
    (hs : m ∣ A+2) (hj : J(A | p) = -1) : Small p m := by
  by_cases h : 2 ∣ A ∧ 2 ∣ B
  · exact split he hs h.1 h.2
  by_cases h3 : m%8=3
  · have := plus hp h3 he hs h
    omega
  have : p*m%8=7 := by rw [Nat.mul_mod,hp,show m%8=7 by omega]
  exact eight he hs (by omega)


/-- The product of any opposite pair has a fixed sign at the input. -/
theorem pair_sign {a b d : ℕ} (hp : 0 < p) (hm : m%4=3)
    (he : p*m+1=4*d*a*b) (hs : m ∣ a+b) : J((a*b:ℕ) | p) = -1 := by
  have ha : 0 < a*b := by
    apply Nat.pos_of_mul_pos_left (show 0 < 4*d*(a*b) by rw [← mul_assoc,← he];omega)
  have hc : b.Coprime m := (show m.Coprime (p*m+1) by simp).symm.of_dvd_left
    ⟨4*d*a,by rw [he,mul_comm b]⟩
  have hb : (b:ℤ).gcd m = 1 := by rw [Int.gcd_natCast_natCast];exact hc
  have hJ : J((a*b:ℕ) | m) = J(-((b:ℤ)^2) | m) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    have hd : m ∣ a*b+b^2 := by rw [sq,← add_mul];exact dvd_mul_of_dvd_left hs _
    exact_mod_cast hd
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hm,
    jacobiSym.sq_one' hb,mul_one] at hJ
  have hv := jacobi_of_neg_one ha (show 4*(a*b) ∣ p*m+1 from ⟨d,by rw [he];ring⟩)
  rw [jacobiSym.mul_right' _ hp.ne' (by omega : m ≠ 0),hJ] at hv
  linarith

/-- A single unscaled divisor criterion captures exactly the first two sizes. -/
theorem exact (hp : p%8=1) (hm : m%4=3) :
    Small p m ↔ ∃ A, A ∣ p*m+1 ∧ m ∣ A+2 ∧ J(A | p) = -1 := by
  constructor
  · rintro ⟨a,d,b,he,hs,hb⟩
    have hj := pair_sign (by omega : 0 < p) hm he hs
    rcases hb with rfl|rfl
    · have h2 : J(2 | p) = 1 := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> omega
      refine ⟨2*a,⟨2*d,by rw [he];ring⟩,?_,?_⟩
      · rw [show 2*a+2=2*(a+1) by ring]
        exact dvd_mul_of_dvd_right hs _
      · rw [mul_one] at hj
        rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,h2,one_mul,hj]
    · have h2 : J(2 | p) = 1 := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
        split_ifs <;> omega
      refine ⟨a,⟨8*d,by rw [he];ring⟩,hs,?_⟩
      rwa [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,h2,mul_one] at hj
  · rintro ⟨A,⟨B,he⟩,hs,hj⟩
    exact force hp hm he hs hj

theorem solve (h : Small p m) (hp : p.Prime) : Sol p := by
  obtain ⟨a,d,b,he,hs,_⟩ := h
  obtain ⟨_,_,_,_,_,H⟩ := source hp (m:=m) ⟨a,d,b,he,hs⟩
  exact H.solve.2

end ESC.Hinge
