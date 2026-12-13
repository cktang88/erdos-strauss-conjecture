module

public import ESC.NormDivisor

@[expose] public section

/-! Change a norm while keeping a prescribed product of prime factors.
The common part need not be coprime to the new cofactor. -/

namespace ESC.NormSwitch

variable {p d u r w j n : ℕ}

/-- After removing r, split the target multiplier across the two factors.
By complementation only divisors a of r with a² ≤ r are needed. -/
theorem split (hc : p.Coprime (4*d*u)) (hn : p^2+4*d*u^2 = r*w) :
    (∃ s, s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p) ↔
    ∃ a b : ℕ, a ∣ r ∧ a^2 ≤ r ∧ b ∣ w ∧ 4*d*u ∣ a*b+p := by
  rw [hn]
  constructor
  · rintro ⟨s,hs,ht⟩
    obtain ⟨a,b,⟨c,hr⟩,⟨e,hw⟩,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hs
    rcases le_total a c with h|h
    · exact ⟨a,b,⟨c,hr⟩,by rw [sq,hr]; exact Nat.mul_le_mul_left _ h,⟨e,hw⟩,ht⟩
    · refine ⟨c,e,⟨a,by rw [hr,mul_comm]⟩,?_,⟨b,by rw [hw,mul_comm]⟩,?_⟩
      · rw [sq,hr]
        exact Nat.mul_le_mul_right _ h
      exact NormDivisor.complement hc (by rw [hn,hr,hw]; ring) ht
  · rintro ⟨a,b,ha,_,hb,ht⟩
    exact ⟨a*b,mul_dvd_mul ha hb,ht⟩

/-- A step of r in du² is a step of four in the reduced norm. -/
theorem translate (hc : p.Coprime (4*d*u)) (hn : p^2+4*n = r*w)
    (hu : d*u^2 = n+r*j) :
    (∃ s, s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p) ↔
    ∃ a b : ℕ, a ∣ r ∧ a^2 ≤ r ∧ b ∣ w+4*j ∧ 4*d*u ∣ a*b+p :=
  split hc (by linarith only [hn,hu])

/-- When carrying 15, the second residue accounts for splitting 3 and 5. -/
theorem fifteen (hc : p.Coprime (4*d*u)) (hn : p^2+44 = 15*w)
    (hu : d*u^2 = 11+15*j) :
    (∃ s, s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p) ↔
    ∃ b : ℕ, b ∣ w+4*j ∧ (4*d*u ∣ b+p ∨ 4*d*u ∣ 3*b+p) := by
  rw [translate hc (n:=11) hn hu]
  constructor
  · rintro ⟨a,b,ha,hl,hb,ht⟩
    have ha' : a = 1 ∨ a = 3 := by
      have h : a < 4 := by nlinarith
      interval_cases a <;> norm_num at *
    rcases ha' with rfl|rfl
    · exact ⟨b,hb,.inl (by simpa using ht)⟩
    · exact ⟨b,hb,.inr ht⟩
  · rintro ⟨b,hb,ht|ht⟩
    · exact ⟨1,b,by decide,by decide,hb,by simpa using ht⟩
    · exact ⟨3,b,by decide,by decide,hb,ht⟩

/-- The smaller target divisor is strictly below p, even if 4du ≥ p. -/
theorem short (hp : p%4 = 1) (hc : p.Coprime (4*d*u)) (hd : 0 < d)
    (hu : 0 < u) (hm : ∃ s, s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p) :
    ∃ s, 0 < s ∧ s < p ∧ s ∣ p^2+4*d*u^2 ∧ 4*d*u ∣ s+p := by
  obtain ⟨s,w,hsw,hms,hle⟩ : ∃ s w, s*w = p^2+4*d*u^2 ∧ 4*d*u ∣ s+p ∧ s ≤ w := by
    obtain ⟨s,⟨w,hw⟩,hs⟩ := hm
    rcases le_total s w with h|h
    · exact ⟨s,w,hw.symm,hs,h⟩
    · exact ⟨w,s,by rw [hw,mul_comm],NormDivisor.complement hc hw.symm hs,h⟩
  obtain ⟨v,hv⟩ := NormDivisor.complement hc hsw hms
  obtain ⟨a,ha⟩ := hms
  obtain ⟨t,ht,hs⟩ := NormDivisor.decode hc hd hu hsw ha hv
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
      (show 0 < 4*d*a*v by omega))
  have hav : a < v := by
    have hav : a ≤ v := Nat.le_of_mul_le_mul_left (by omega : 4*d*u*a ≤ 4*d*u*v)
      (by positivity)
    apply lt_of_le_of_ne hav
    intro he
    have hta : t.Coprime a := (show t.Coprime (p*t+1) by simp).of_dvd_right
      ⟨4*d*v,by rw [ht];ring⟩
    have h2 : t ∣ 2 := hta.dvd_of_dvd_mul_left ⟨u,by rw [← hs,← he]; ring⟩
    have h4 : 4 ∣ p*t+1 := ⟨d*a*v,by rw [ht];ring⟩
    have ht4 : (p*t)%4 = 3 := by omega
    rw [Nat.mul_mod,hp] at ht4
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have hst : s*t = 4*d*a^2+1 := by
    linarith only [ht,congrArg (· * t) ha,congrArg (4*d*a * ·) hs]
  refine ⟨s,Nat.pos_of_mul_pos_right (show 0 < s*t by omega),?_,⟨w,hsw.symm⟩,a,ha⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=t)
  have h1 := Nat.mul_le_mul_left (4*d*a) (show a+1 ≤ v by omega)
  linarith only [ht,hst,h1,Nat.le_mul_of_pos_right d ha0,hd]

end ESC.NormSwitch
