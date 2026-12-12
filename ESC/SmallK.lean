module

public import ESC.Negative
public import ESC.One

@[expose] public section

/-! Necessary divisor restrictions at the first four reciprocal offsets. -/

namespace ESC.SmallK

open scoped NumberTheorySymbols
open ESC.One

variable {p t q b w a : ℕ}

private theorem avoids (hp : p.Prime) (ho : p%4 = 1) (hn : ¬ UnitHit p)
    (ht : t%4 = 3) (hd : 4*a ∣ p*t+1) : ¬ t ∣ a+1 := by
  intro h
  apply hn
  exact Rows.hit (U:=0) (R:=0) (T:=t+1) hp ho
    (.inr (.inr ⟨t,a,ht,by omega,by rwa [mul_comm t],h⟩))

private theorem four (hp : p.Prime) (ho : p%4 = 1) (hn : ¬ UnitHit p)
    (ht : t%4 = 3) (he : p*t+1 = 4*b*(q*w)) :
    ¬ t ∣ q+1 ∧ ¬ t ∣ b*q+1 ∧ ¬ t ∣ w+1 ∧ ¬ t ∣ b*w+1 :=
  ⟨avoids hp ho hn ht ⟨b*w,by rw [he]; ring⟩,
   avoids hp ho hn ht ⟨w,by rw [he]; ring⟩,
   avoids hp ho hn ht ⟨b*q,by rw [he]; ring⟩,
   avoids hp ho hn ht ⟨q,by rw [he]; ring⟩⟩

/-- One symbol identity covers all reciprocal indices and all divisors. -/
theorem reciprocal_sign (hp : 0 < p) (ht : 0 < t) (hq : 0 < q)
    (hd : 4*q ∣ p*t+1) (h : J(q | p) = -1) : J(q | t) = -1 := by
  have hj := jacobi_of_neg_one hq hd
  rw [jacobiSym.mul_right' _ hp.ne' ht.ne',h] at hj
  linarith

private theorem small_mod (hp : p.Prime) (hm : Mordell p) (hn : ¬ UnitHit p)
    (h : (t=3 ∧ b=1) ∨ (t=7 ∧ b=2) ∨ (t=11 ∧ b=3) ∨ (t=15 ∧ b=2))
    (he : p*t+1 = 4*b*(q*w)) :
    (t=3 → q%3=1) ∧ (t=7 → q%7 ∈ [1,2,4]) ∧
    (t=11 → q%11 ∈ [1,2,3,4,5,6,9]) ∧ (t=15 → q%15 ∈ [1,2,4,8]) := by
  have ho : p%4=1 := by simp [Mordell] at hm; omega
  have ht : t%4=3 := by omega
  obtain ⟨h1,h2,h3,h4⟩ := four hp ho hn ht he
  have tab (n k : ℕ) (hh : (n=3 ∧ k=1) ∨ (n=7 ∧ k=2) ∨ (n=11 ∧ k=3) ∨ (n=15 ∧ k=2)) :
      ∀ i j : Fin n, 4*k*(i.val*j.val)%n=1 →
      (i.val+1)%n ≠ 0 → (k*i.val+1)%n ≠ 0 → (j.val+1)%n ≠ 0 → (k*j.val+1)%n ≠ 0 →
      (n=3 → i.val=1) ∧ (n=7 → i.val ∈ [1,2,4]) ∧
      (n=11 → i.val ∈ [1,2,3,4,5,6,9]) ∧ (n=15 → i.val ∈ [1,2,4,8]) := by
    rcases hh with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  have hq := Nat.mod_lt q (by omega : 0<t)
  have hw := Nat.mod_lt w (by omega : 0<t)
  have hv : 4*b*(q%t*(w%t))%t = 1 := by
    have hm' := ((Nat.mod_modEq q t).mul (Nat.mod_modEq w t)).mul_left (4*b)
    unfold Nat.ModEq at hm'
    rw [hm',← he,Nat.add_mod,Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (by omega : 1<t)]
  have hf := tab t b h ⟨_,hq⟩ ⟨_,hw⟩ hv
  have hf' := hf
    (fun e => h1 ((((Nat.mod_modEq q t).add_right 1).dvd_iff (dvd_refl _)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr e)))
    (fun e => h2 (((((Nat.mod_modEq q t).mul_left b).add_right 1).dvd_iff (dvd_refl _)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr e)))
    (fun e => h3 ((((Nat.mod_modEq w t).add_right 1).dvd_iff (dvd_refl _)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr e)))
    (fun e => h4 (((((Nat.mod_modEq w t).mul_left b).add_right 1).dvd_iff (dvd_refl _)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr e)))
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simpa using hf'

/-- Every negative prime in these four rows forces a unit quotient unless it is
in one of two residue classes in the row at eleven. -/
theorem exceptional (hp : p.Prime) (hm : Mordell p) (hn : ¬ UnitHit p)
    (ht : t=3 ∨ t=7 ∨ t=11 ∨ t=15) (hq : q.Prime)
    (hd : 4*q ∣ p*t+1) (h : J(q | p) = -1) :
    t=11 ∧ (q%11=2 ∨ q%11=6) := by
  have h11 : 11 ≤ q := by
    by_contra! hl
    have := hm.small_symbol hq.pos hl
    omega
  have hj := reciprocal_sign hp.pos (by omega : 0 < t) hq.pos hd h
  have h24 : p%24 = 1 := by simp [Mordell] at hm; omega
  obtain ⟨b,hb,hb'⟩ : ∃ b, ((t=3 ∧ b=1) ∨ (t=7 ∧ b=2) ∨ (t=11 ∧ b=3) ∨
      (t=15 ∧ b=2)) ∧ 4*b ∣ p*t+1 := by
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨3,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
  obtain ⟨v,hv⟩ := hb'
  have hqv : q ∣ v :=
    (hq.dvd_mul.mp (show q ∣ 4*b*v by rw [← hv];exact dvd_trans (Nat.dvd_mul_left _ _) hd)).resolve_left
      (fun hh => by
        rcases hq.dvd_mul.mp hh with hh|hh
        · have := Nat.le_of_dvd (by decide : 0<4) hh; omega
        · have := Nat.le_of_dvd (by omega : 0<b) hh; omega)
  obtain ⟨w,rfl⟩ := hqv
  have hh := small_mod hp hm hn hb hv
  rw [jacobiSym.mod_left,← Int.natCast_emod] at hj
  rcases ht with rfl|rfl|rfl|rfl <;> simp at hh
  · rw [hh] at hj; norm_num at hj
  · rcases hh with h|h|h <;> rw [h] at hj <;> norm_num at hj
  · rcases hh with h|h|h|h|h|h|h <;> rw [h] at hj <;> norm_num at hj <;> omega
  · rcases hh with h|h|h|h <;> rw [h] at hj <;> norm_num at hj

private theorem no_pair {u v x : ℕ} (hn : ¬ QuickII (p/4))
    (hx : x=p/4+3) (hb : 27 ≤ p/4) (hu : u ∣ x) (hv : v ∣ x) : ¬ 11 ∣ u+v := by
  intro ht
  obtain ⟨k,hk⟩ := hv
  apply hn
  refine ⟨3,by decide,by simpa using hb,u*k,.inr ?_⟩
  unfold Transfer.FixedAt
  rw [← hx,sq]
  exact ⟨Nat.mul_dvd_mul hu ⟨v,by rw [hk,mul_comm]⟩,
    by rw [hk,← add_mul,add_comm v];exact dvd_mul_of_dvd_left ht _⟩

/-- Strip one mandatory 3. Under both failures every divisor left in either
row avoids 7, 8 and 10 modulo 11. -/
theorem joint (hp : p.Prime) (hm : Mordell p) (hn : ¬ UnitHit p)
    (hQ : ¬ QuickII (p/4)) (hd : q ∣ (p+11)/12 ∨ q ∣ (p*11+1)/12) :
    q%11 ≠ 7 ∧ q%11 ≠ 8 ∧ q%11 ≠ 10 := by
  have h24 : p%24=1 := by simp [Mordell] at hm; omega
  have hb : 27 ≤ p/4 := by have := hp.two_le; simp [Mordell] at hm; omega
  rcases hd with hd|⟨w,hw⟩
  · have hx : 3*((p+11)/12) = p/4+3 := by omega
    have hq := Nat.dvd_mul_left_of_dvd hd 3
    have h1 := no_pair hQ hx hb hq (one_dvd _)
    have h2 := no_pair hQ hx hb hq (Nat.dvd_mul_right 3 _)
    have h3 := no_pair hQ hx hb (Nat.mul_dvd_mul_left 3 hd) (one_dvd _)
    omega
  · have h := (small_mod (b:=3) (t:=11) (q:=q) (w:=w) hp hm hn (by decide)
      (by omega)).2.2.1 rfl
    simp at h
    omega

/-- In the three classes 4 modulo 5 both rows carry a 5 after removal of 3.
Every divisor in either full row must then be a square residue modulo 11. -/
theorem joint_five (hp : p.Prime) (hm : Mordell p) (hn : ¬ UnitHit p)
    (hQ : ¬ QuickII (p/4)) (h5 : p%5 = 4)
    (hd : q ∣ (p+11)/4 ∨ q ∣ (p*11+1)/4) : q%11 ∈ [1,3,4,5,9] := by
  have h24 : p%24=1 := by simp [Mordell] at hm; omega
  have h11 : ¬ 11 ∣ p := by
    intro h
    have := (Nat.dvd_prime hp).mp h
    omega
  obtain ⟨v,hv,h0,hd⟩ : ∃ v, ((p+11)/12=5*v ∨ (p*11+1)/12=5*v) ∧ ¬11∣v ∧ q∣15*v := by
    rcases hd with hd|hd
    · refine ⟨(p+11)/60,.inl (by omega),by omega,?_⟩
      rwa [← show (p+11)/4 = 15*((p+11)/60) by omega]
    · refine ⟨(p*11+1)/60,.inr (by omega),by omega,?_⟩
      rwa [← show (p*11+1)/4 = 15*((p*11+1)/60) by omega]
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  have h0' : ¬11 ∣ b := fun e => h0 (e.trans hb)
  have test (i : ℕ) (hi : i ∣ 5*v) := joint hp hm hn hQ
    (hv.imp (fun e => by rwa [e]) (fun e => by rwa [e]) :
      i ∣ (p+11)/12 ∨ i ∣ (p*11+1)/12)
  have h1 := test b (Nat.dvd_mul_left_of_dvd hb 5)
  have h2 := test (5*b) (Nat.mul_dvd_mul_left 5 hb)
  have hb' : b%11 ∈ [1,3,4,5,9] := by
    have hl := Nat.mod_lt b (by decide : 0 < 11)
    interval_cases h : b%11 <;> simp <;> omega
  have ha' : a ∈ [1,3,5,15] := by
    have := Nat.le_of_dvd (by decide : 0<15) ha
    interval_cases a <;> first | decide | contradiction
  rw [Nat.mul_mod]
  simp at ha' hb'
  rcases ha' with h|h|h|h <;> rw [h] <;> rcases hb' with h|h|h|h|h <;> rw [h] <;> decide

/-- These two product patterns also handle four negative occurrences by
grouping two of them into a single divisor. -/
theorem repair_eleven (hp : p.Prime) (hm : Mordell p)
    (hd : q*b ∣ (p+11)/12 ∨ q*b ∣ (p*11+1)/12)
    (h : (q%11=2 ∧ b%11=3) ∨ (q%11=6 ∧ b%11=4)) :
    QuickII (p/4) ∨ Sol p := by
  have h24 : p%24=1 := by simp [Mordell] at hm; omega
  obtain ⟨u,v,huv,hs⟩ : ∃ u v : ℕ, u*v=3*(q*b) ∧ 11 ∣ u+v := by
    rcases h with h|h
    · exact ⟨q,3*b,by ring,by omega⟩
    · exact ⟨3*q,b,by ring,by omega⟩
  rcases hd with ⟨w,hw⟩|⟨w,hw⟩
  · left
    by_contra hn
    have hx : u*v*w=p/4+3 := by rw [huv,mul_assoc,← hw]; omega
    have hb : 27 ≤ p/4 := by have := hp.two_le; simp [Mordell] at hm; omega
    exact no_pair hn hx hb ⟨v*w,by ring⟩ ⟨u*w,by ring⟩ hs
  · right
    exact Windows.sol (S:=0) (E:=12) (B:=0) (C:=0) hp (.inr (.inl
      ⟨11,u,v,w,by decide,by decide,by rw [mul_assoc 4 u,huv,mul_assoc 4,mul_assoc 3,← hw]; omega,hs⟩))

end ESC.SmallK
