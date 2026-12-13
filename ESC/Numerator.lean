module

public import ESC.FreeRow

@[expose] public section

/-! Three unit fractions with arbitrary numerator over a prime.
One divisor suffices, including when the row contains the prime. -/
namespace ESC.Numerator

open scoped NumberTheorySymbols
variable {p A W s D y z q : ℕ}

def Three (A p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    A*x*y*z = p*(x*y+x*z+y*z)

def Test (A p W : ℕ) : Prop :=
  ∃ s D : ℕ, p+s=A*W ∧ D ∣ W^2 ∧ s ∣ p^2+A*D

/-- The second divisibility follows by multiplication by the complementary
divisor, with no cancellation against W. -/
theorem read (hp : 0 < p) (hc : p.Coprime A) (ht : Test A p W) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ A*W*y*z=p*(W*y+W*z+y*z) := by
  obtain ⟨s,D,he,⟨C,hC⟩,hd⟩ := ht
  have hw := Nat.pos_of_mul_pos_left (show 0 < A*W by omega)
  have hs := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hsa : s.Coprime A := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    have hv := Nat.gcd_dvd_left s A
    have hu := Nat.gcd_dvd_right s A
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd ((Nat.dvd_add_left hv).mp (he.symm ▸ dvd_mul_of_dvd_left hu W)) hu
  have hy : s ∣ p*W+D := by
    apply hsa.dvd_of_dvd_mul_left
    rw [show A*(p*W+D)=p*s+(p^2+A*D) by linear_combination 0*he - p*he]
    exact dvd_add (Nat.dvd_mul_left ..) hd
  have hz : s ∣ p*W+p^2*C := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right s W)).mp
    rw [show p*W+p^2*C+s*W=(p^2+A*D)*C by
      linear_combination W*he + A*hC]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  have h1 := Nat.pos_of_mul_pos_left (show 0 < s*y by rw [← hy];positivity)
  have h2 := Nat.pos_of_mul_pos_left (show 0 < s*z by rw [← hz];positivity)
  refine ⟨y,z,h1,h2,?_⟩
  rw [← he]
  apply Nat.eq_of_mul_eq_mul_left hs
  linear_combination p*W*hy - s*z*hy - D*hz - p^2*hC

/-- At a term divisible by p, one of the two complementary factors
contains a spare p. Choose the other orientation. -/
theorem write (hp : p.Prime) (hw : 0 < W) (hd : p ∣ W)
    (hy : 0 < y) (hz : 0 < z)
    (he : A*W*y*z=p*(W*y+W*z+y*z)) : Test A p W := by
  have hl : p < A*W := by
    apply Nat.lt_of_mul_lt_mul_right (a:=y*z)
    rw [← mul_assoc (A*W),he]
    have := hp.pos
    nlinarith [show 0 < p*(W*y+W*z) by positivity]
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hl.le
  obtain ⟨t,ht⟩ : p ∣ s := (Nat.dvd_add_right dvd_rfl).mp
    (by rw [← hs];exact dvd_mul_of_dvd_right hd _)
  rw [ht] at hs
  have hr : t*y*z=W*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination he - y*z*hs
  have h1 : W ≤ t*y := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [hr,mul_add];omega
  have h2 : W ≤ t*z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [mul_right_comm,hr,mul_add];omega
  obtain ⟨F,hF⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨G,hG⟩ := Nat.exists_eq_add_of_le h2
  have hFG : F*G=W^2 := by
    linear_combination t*hr - t*z*hF - F*hG + W*hF
  have aux (U V Y : ℕ) (hUV : W^2=U*V) (hU : t*Y=W+U) (hV : p ∣ V) :
      Test A p W := by
    obtain ⟨b,rfl⟩ := hV
    refine ⟨p*t,p*U,hs.symm,⟨b,by rw [hUV];ring⟩,?_⟩
    apply (Nat.dvd_add_left (Nat.dvd_mul_right (p*t) p)).mp
    exact ⟨A*Y,by linear_combination 0*hs - p*hs - A*p*hU⟩
  rcases hp.dvd_mul.mp (show p ∣ F*G by rw [hFG];exact hd.trans (dvd_pow_self _ (by decide))) with h|h
  · exact aux G F z (by rw [← hFG,mul_comm]) hG h
  · exact aux F G y hFG.symm hF h

theorem Three.multiple (hp : p.Prime) (hc : p.Coprime A) (h : Three A p) :
    ∃ W, p ∣ W ∧ Test A p W := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  have hd : p ∣ A*x*y*z := ⟨_,he⟩
  rcases hp.dvd_mul.mp hd with hxy|hdz
  · rcases hp.dvd_mul.mp hxy with hax|hdy
    · exact ⟨x,hc.dvd_of_dvd_mul_left hax,write hp hx (hc.dvd_of_dvd_mul_left hax) hy hz he⟩
    · exact ⟨y,hdy,write hp hy hdy hx hz (by linear_combination he)⟩
  · exact ⟨z,hdz,write hp hz hdz hx hy (by linear_combination he)⟩

theorem criterion (hp : p.Prime) (hc : p.Coprime A) :
    Three A p ↔ ∃ W, Test A p W := by
  constructor
  · intro h
    obtain ⟨W,_,H⟩ := h.multiple hp hc
    exact ⟨W,H⟩
  · rintro ⟨W,H⟩
    obtain ⟨y,z,hy,hz,he⟩ := read hp.pos hc H
    obtain ⟨s,_,hs,_⟩ := H
    exact ⟨W,y,z,Nat.pos_of_mul_pos_left (show 0 < A*W by have := hp.pos;omega),hy,hz,he⟩

theorem prescribed (hp : p.Prime) (hc : p.Coprime (4*q)) :
    FreeRow.At p q ↔ Three (4*q) p :=
  (criterion hp hc).symm

/-- A solution at a multiple scales down to a solution at four. -/
theorem Three.scale (hq : 0 < q) (h : Three (4*q) p) : Sol p := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  refine ⟨q*x,q*y,q*z,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  linear_combination q^2*he

/-- Failure of the direct branch forces some genuinely larger numerator
to be representable if the original prime can be solved at all. -/
def Larger (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ 11 ≤ q ∧ J(q | p) = -1 ∧ Three (4*q) p

variable {M : ℕ}

theorem larger_iff (hp : (4*M+1).Prime) (hm : Mordell (4*M+1))
    (hn : ¬ QuickII M) : Sol (4*M+1) ↔ Larger (4*M+1) := by
  constructor
  · intro h
    have h3 : M%3=0 := by simp [Mordell] at hm;omega
    obtain ⟨q,hq,hj,ha⟩ := FreeRow.of_tight (((quick_or_tight hp h3).mp h).resolve_left hn)
    have hq11 : 11 ≤ q := by
      by_contra! hl
      have := hm.small_symbol hq.pos hl
      omega
    have hc : (4*M+1).Coprime q := by
      have : NeZero (4*M+1) := ⟨hp.ne_zero⟩
      apply Nat.Coprime.symm
      rw [Nat.Coprime,← Int.gcd_natCast_natCast]
      by_contra hh
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hh] at hj
      contradiction
    have h4 : (4*M+1).Coprime 4 := by
      rw [Nat.coprime_comm,add_comm,Nat.coprime_add_mul_left_right]
      simp
    exact ⟨q,hq,hq11,hj,(prescribed hp (h4.mul_right hc)).mp ha⟩
  · rintro ⟨q,hq,_,_,H⟩
    exact H.scale hq.pos

theorem conjecture_iff :
    Conjecture ↔ ∀ M : ℕ, (4*M+1).Prime → Mordell (4*M+1) →
      ¬ QuickII M → Larger (4*M+1) := by
  rw [FreeRow.conjecture_iff]
  constructor
  · intro h M hp hm hn
    exact (larger_iff hp hm hn).mp
      ((FreeRow.exact hp (by simp [Mordell] at hm;omega)).mpr (h M hp hm))
  · intro h M hp hm
    have h3 : M%3=0 := by simp [Mordell] at hm;omega
    apply (FreeRow.exact hp h3).mp
    by_cases hi : QuickII M
    · exact (quick_or_tight hp h3).mpr (.inl hi)
    exact (larger_iff hp hm hi).mpr (h M hp hm hi)

end ESC.Numerator
