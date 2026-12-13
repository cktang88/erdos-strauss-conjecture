module

public import ESC.SecondPrime
public import ESC.Unitary
public import ESC.SmallRoot
public import ESC.Mixing

@[expose] public section

/-! Two negative prime occurrences and a test on the remaining cofactor. -/
namespace ESC.Encounter

open scoped NumberTheorySymbols
open ESC.Leaves ESC.Unitary

variable {p t q r a d v m : ℕ}

/-- Remove two prime occurrences, one from each of d and a*v.
They need not be distinct. Only one of the complementary divisors is
tested for its residue. Both have size bounds after restoring the primes. -/
structure Test (p t q r m : ℕ) : Prop where
  seed : q.Prime
  negative : J(q | p) = -1
  next : r.Prime
  sign : J(r | p) = -1
  row : p*t+1 = 4*q*r*m
  range : r*t^2 < p^2
  pair : ∃ D E : ℕ, m^2 = D*E ∧ 4 ≤ D ∧ t ∣ 4*r*D+1 ∧
    t^2 < 4*r*D ∧ 4*r*D < p^2 ∧ t^2 < 4*r*q^2*E ∧ 4*r*q^2*E < p^2

def Found (p t : ℕ) : Prop := ∃ q r m, Test p t q r m

/-- All the inequalities and sign constraints can be discarded in the
sufficient direction. The remaining divisibility is still essential. -/
theorem of_divisor {D : ℕ} (eq : p*t+1 = 4*q*r*m)
    (hd : D ∣ m^2) (hs : t ∣ 4*r*D+1) : Opposite p t := by
  have hrow : p*t+1 = 4*q*(r*m) := by rw [eq]; ring
  have hd' : r*D ∣ (r*m)^2 := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
  obtain ⟨u,v,⟨w,hw⟩,ht⟩ := (Mixing.target hrow).mp
    ⟨r*D,hd',by rwa [← mul_assoc]⟩
  exact ⟨u,w,q*v,by rw [hrow,hw];ring,ht⟩

theorem Found.opposite (hf : Found p t) : Opposite p t := by
  obtain ⟨q,r,m,h⟩ := hf
  obtain ⟨D,E,hd,_,hs,_⟩ := h.pair
  exact of_divisor h.row ⟨E,hd⟩ hs

/-- The cutoff applies even when the removed q divides the smaller factor.
In that case we test the larger of the two square multiples. -/
theorem sizes (hr : Root p t a d) (hav : a < v) (eq : p*t+1 = 4*d*a*v) :
    t^2 < 4*d*a^2 ∧ 4*d*a^2 < p^2 ∧ t^2 < 4*d*v^2 ∧ 4*d*v^2 < p^2 := by
  have ht : 0 < t := by have := hr.residue; omega
  have hd := hr.lower
  have ha := hr.nonunit
  have hlt : 3*t < p := by
    have := hr.bound
    nlinarith only [this,Nat.mul_le_mul_right (t^2) hd]
  have hleft : t^2 < 4*d*a^2 := by
    have hh := hr.short
    by_contra! bad
    have he := Nat.le_antisymm hh bad
    have hon : t ∣ 1 :=
      (Nat.dvd_add_right (show t ∣ 4*d*a^2 by rw [←he,sq];exact Nat.dvd_mul_right _ _)).mp hr.congruence
    have := Nat.eq_one_of_dvd_one hon
    have := hr.residue
    omega
  have hmid := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hav (by decide : 2 ≠ 0))
    (by omega : 0 < 4*d)
  have hright : 4*d*v^2 < p^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4*d*a^2)
    calc
      _ = (p*t+1)^2 := by rw [eq]; ring
      _ < (t^2+1)*p^2 := by nlinarith only [hlt,ht]
      _ ≤ _ := Nat.mul_le_mul_right _ hleft
  exact ⟨hleft,hmid.trans hright,hleft.trans hmid,hright⟩

private theorem pack {x y : ℕ} (hx : 1 < x) (hy : 0 < y)
    (he : p*t+1 = 4*d*x*y) (ht : t ∣ x+y)
    (hx' : t^2 < 4*d*x^2) (hx'' : 4*d*x^2 < p^2)
    (hy' : t^2 < 4*d*y^2) (hy'' : 4*d*y^2 < p^2)
    (hb : d*t^2 < p^2)
    (hq : q.Prime) (hqj : J(q | p) = -1) (hqy : q ∣ y)
    (hr : r.Prime) (hrj : J(r | p) = -1) (hrd : r ∣ d) :
    Found p t := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
    (Nat.pos_of_mul_pos_right (show 0 < 4*d*x*y by omega)))
  have hle := Nat.le_of_dvd hd hrd
  have hcon := (root_iff he).mpr ht
  obtain ⟨w,rfl⟩ := hrd
  obtain ⟨z,rfl⟩ := hqy
  have hw := Nat.pos_of_mul_pos_left hd
  have h1 : 4*r*(w*x^2) = 4*(r*w)*x^2 := by ring
  have h2 : 4*r*q^2*(w*z^2) = 4*(r*w)*(q*z)^2 := by ring
  refine ⟨q,r,w*x*z,hq,hqj,hr,hrj,by rw [he];ring,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hb,w*x^2,w*z^2,by ring,?_,?_⟩
  · exact le_trans (show 4 ≤ x^2 by nlinarith) (Nat.le_mul_of_pos_left _ hw)
  · rw [h1,h2]
    exact ⟨hcon,hx',hx'',hy',hy''⟩

theorem of_hit (h : Core p) (hh : HitAt p t) : Found p t := by
  obtain ⟨a,d,v,hr,hav,_,he⟩ := hh
  have ht := (root_iff he).mp hr.congruence
  obtain ⟨ha,ha',hv,hv'⟩ := sizes hr hav he
  have hd := hr.lower
  have han := hr.nonunit
  have ho : Odd p := by have hm := h.mordell; simp [Mordell] at hm; exact Nat.odd_iff.mpr (by omega)
  have hj : J((a*v : ℕ) | p) = -1 := by
    simpa using SecondPrime.cofactor_sign ho hr.sign (m:=a*v) (t:=t) (by rw [he]; ring) 0
  obtain ⟨q,hq,hqd,hqj⟩ := GlobalII.negative_prime (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < v)) hj
  obtain ⟨r,hr',hrd,hrj⟩ := GlobalII.negative_prime (by omega : 0 < d) hr.sign
  rcases hq.dvd_mul.mp hqd with hqa|hqv
  · exact pack (x:=v) (y:=a) (by omega) (by omega) (by rw [he];ring) (by rwa [add_comm])
      hv hv' ha ha' hr.bound hq hqj hqa hr' hrj hrd
  · exact pack han (by omega) he ht ha ha' hv hv' hr.bound hq hqj hqv hr' hrj hrd

theorem exact (h : Core p) (hn : ¬ First p) : HitAt p t ↔ Found p t :=
  ⟨of_hit h,fun hf => (iff_opposite h hn).mpr hf.opposite⟩

/-- Each task is a universal statement still to be proved. -/
def Need (i : ℕ) : Prop :=
  ∀ p, Core p → ¬ First p → p%5 = i → (i = 1 → ¬ SmallRoot.Pattern p) →
    ∃ t, 19 ≤ t ∧ Found p t

theorem need (hc : Conjecture) (i : ℕ) : Need i := by
  intro p h hn hp5 hsmall
  obtain ⟨t,a,d,v,hr,hav,ha,he⟩ := Unitary.conjecture_iff_remaining.mp hc p h hn
  rcases SmallRoot.bound h hr ⟨v,he⟩ with hl|⟨rfl,h5,_⟩
  · exact ⟨t,hl,of_hit h ⟨a,d,v,hr,hav,ha,he⟩⟩
  · exact (hsmall (hp5.symm.trans h5) (SmallRoot.pattern h hr ⟨v,he⟩)).elim

theorem conjecture_iff : Conjecture ↔ Need 1 ∧ Need 4 := by
  refine ⟨fun hc => ⟨need hc 1, need hc 4⟩,?_⟩
  rintro ⟨h1,h4⟩
  apply Unitary.conjecture_iff_remaining.mpr
  intro p h hn
  by_cases hpat : SmallRoot.Pattern p
  · exact ⟨11, (SmallRoot.iff_pattern h hn).mpr hpat⟩
  have hp : p%5 = 1 ∨ p%5 = 4 := by have hm := h.mordell; simp [Mordell] at hm; omega
  obtain ⟨t,_,ht⟩ := hp.elim (fun h5 => h1 p h hn h5 (fun _ => hpat))
    (fun h5 => h4 p h hn h5 (fun _ => hpat))
  exact ⟨t,(exact h hn).mpr ht⟩

end ESC.Encounter
