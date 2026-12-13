module

public import ESC.NormDivisor

@[expose] public section

/-! Parity of the distinct norm divisor residues after filtering modulo 4u. -/

namespace ESC.NormParity

open scoped NumberTheorySymbols

variable {p q u s w : ℕ}

/-- On the filtered divisors s, the quotient (s+p)/(4u) modulo q encodes
the residue of s modulo 4qu, including when q divides u. -/
def support (p q u : ℕ) : Finset (ZMod q) :=
  ((p^2 + 4*q*u^2).divisors.filter (fun s => 4*u ∣ s+p)).image (fun s : ℕ => (((s+p)/(4*u) : ℕ) : ZMod q))

theorem mem {z : ZMod q} (hp : 0 < p) (hu : 0 < u) :
    z ∈ support p q u ↔ ∃ s a : ℕ, s ∣ p^2 + 4*q*u^2 ∧ s+p = 4*u*a ∧ (a : ZMod q) = z := by
  rw [support,Finset.mem_image]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hd,h4⟩ := Finset.mem_filter.mp hs
    exact ⟨s,_,(Nat.mem_divisors.mp hd).1,(Nat.mul_div_cancel' h4).symm,rfl⟩
  · rintro ⟨s,a,hs,he,rfl⟩
    refine ⟨s,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hs,by positivity⟩,a,he⟩,?_⟩
    rw [he,Nat.mul_div_cancel_left _ (by positivity)]

/-- Delete the only possible fixed point before pairing the remaining elements. -/
theorem odd_card {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α) (a : α)
    (hc : ∀ x ∈ S, f x ∈ S) (hi : ∀ x ∈ S, f (f x) = x)
    (hf : ∀ x ∈ S, f x = x ↔ x = a) : Odd S.card ↔ a ∈ S := by
  have he : (∑ _x ∈ S.erase a, (1 : ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun x _ => f x)
    · intros; decide
    · intro x hx _
      exact fun h => (Finset.mem_erase.mp hx).1 ((hf x (Finset.mem_erase.mp hx).2).mp h)
    · intro x hx
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨?_, hc x hm⟩
      intro h
      have hh := (hf _ (hc x hm)).mpr h
      rw [hi x hm] at hh
      exact hne (hh.trans h)
    · intro x hx
      exact hi _ (Finset.mem_erase.mp hx).2
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero] at he
  by_cases ha : a ∈ S
  · have := Finset.card_erase_add_one ha
    exact iff_of_true (Nat.odd_iff.mpr (by omega)) ha
  · rw [Finset.erase_eq_of_notMem ha] at he
    exact iff_of_false (by rw [Nat.odd_iff]; omega) ha

private theorem cofactor (hc : p.Coprime (4*q*u)) (he : p^2+4*q*u^2 = s*w)
    (hs : 4*u ∣ s+p) : 4*u ∣ w+p := by
  have h : p.Coprime (4*u) := hc.of_dvd_right ⟨q,by ring⟩
  apply h.symm.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_left (show 4*u ∣ 4*q*u^2 from ⟨q*u,by ring⟩)).mp
  obtain ⟨b,hb⟩ := hs
  exact ⟨b*w,by linarith only [he,congrArg (· * w) hb]⟩

/-- The second square root modulo q would contradict reciprocity. -/
theorem excluded (hp : p%4 = 1) (hq : q%4 = 3) (hj : J(q | p) = -1)
    (hc : p.Coprime (4*q*u)) (hs : s ∣ p^2+4*q*u^2) (h4 : 4*u ∣ s+p) :
    (s : ZMod q) ≠ p := by
  intro he
  have hs4 : s%4 = 3 := by
    have : 4 ∣ s+p := dvd_trans (Nat.dvd_mul_right _ _) h4
    omega
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have hsp : J(s | q) = J(p | q) := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show s%q = p%q from (ZMod.natCast_eq_natCast_iff s p q).mp he)
  have hqs : J(q | s) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hq hs4,hsp,
      jacobiSym.quadratic_reciprocity_one_mod_four hp (Nat.odd_iff.mpr (by omega)),hj]
    decide
  have hps : (p : ℤ).gcd s = 1 := by
    rw [Int.gcd_natCast_natCast]
    apply Nat.Coprime.of_dvd_right hs
    rw [pow_two,Nat.coprime_mul_left_add_right,pow_two,← mul_assoc]
    exact hc.mul_right (hc.of_dvd_right (Nat.dvd_mul_left _ _))
  have h : J(4*(q:ℤ)*u^2 | s) = J(-((p:ℤ)^2) | s) := by
    symm
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add,add_comm]
    exact_mod_cast hs
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four ho,hqs,
    jacobiSym.pow_left,jacobiSym.neg _ ho,jacobiSym.sq_one' hps,
    ZMod.χ₄_nat_three_mod_four hs4] at h
  linarith only [h,sq_nonneg (J(u | s))]

/-- A symmetric relation gives a unique partner and only zero can partner itself. -/
theorem zero_iff {K : Type*} [Field K] [DecidableEq K] (S : Finset K) (a b : K)
    (ha : a ≠ 0) (hne : ∀ x ∈ S, b*x ≠ 2*a)
    (hc : ∀ x ∈ S, ∃ y ∈ S, b*x*y = a*(x+y)) :
    Odd S.card ↔ 0 ∈ S := by
  let f (x : K) := a*x / (b*x-a)
  have pair (x y : K) (he : b*x*y = a*(x+y)) : f x = y := by
    have hn : b*x-a ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,mul_add] at he
      have hx : x = 0 := (mul_eq_zero.mp (show a*x=0 by linear_combination -he)).resolve_left ha
      rw [hx,mul_zero,zero_sub] at h
      exact ha (neg_eq_zero.mp h)
    exact (div_eq_iff hn).mpr (by linear_combination -he)
  have both (x : K) (hx : x ∈ S) : f x ∈ S ∧ f (f x) = x ∧ (f x = x ↔ x = 0) := by
    obtain ⟨y,hy,he⟩ := hc x hx
    rw [pair x y he]
    refine ⟨hy,pair y x (by rw [mul_right_comm,he,add_comm x]),?_⟩
    constructor
    · intro heq
      subst y
      have h : (b*x-2*a)*x = 0 := by linear_combination he
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hne x hx))
    · intro h
      subst x
      simp [ha] at he
      exact he
  exact odd_card S f 0 (fun x hx => (both x hx).1) (fun x hx => (both x hx).2.1)
    (fun x hx => (both x hx).2.2)

/-- Complementary filtered divisors yield a symmetric bilinear equation. -/
theorem paired (hp : 0 < p) (hu : 0 < u) (hc : p.Coprime (4*q*u)) :
    ∀ x ∈ support p q u, ∃ y ∈ support p q u, 4*u*x*y = p*(x+y) := by
  intro x hx
  obtain ⟨s,a,⟨w,he⟩,hs,rfl⟩ := (mem hp hu).mp hx
  obtain ⟨b,hw⟩ := cofactor hc he ⟨a,hs⟩
  refine ⟨b,(mem hp hu).mpr ⟨w,b,⟨s,he.trans (mul_comm _ _)⟩,hw,rfl⟩,?_⟩
  have eq : 4*u*a*b = p*(a+b)+q*u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*u by positivity)
    linarith only [he,congrArg₂ (· * ·) hs hw,congrArg (p * ·) hs,congrArg (p * ·) hw]
  have h := congrArg (fun n : ℕ => (n : ZMod q)) eq
  simpa using h

/-- No safe-prime condition or coprimality of q and u is needed. -/
theorem parity (hp : p%4 = 1) (hq : q.Prime) (h4 : q%4 = 3)
    (hj : J(q | p) = -1) (hc : p.Coprime (4*q*u)) (hu : 0 < u) :
    Odd (support p q u).card ↔ 0 ∈ support p q u := by
  let : Fact q.Prime := ⟨hq⟩
  have hpq : (p : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hq.coprime_iff_not_dvd.mp (hc.of_dvd_right (show q ∣ 4*q*u from ⟨4*u,by ring⟩)).symm
  refine zero_iff _ (p : ZMod q) (4*u) hpq ?_ (paired (by omega) hu hc)
  intro x hx h
  obtain ⟨s,a,hs,he,rfl⟩ := (mem (by omega : 0 < p) hu).mp hx
  apply excluded hp h4 hj hc hs ⟨a,he⟩
  have e := congrArg (fun n : ℕ => (n : ZMod q)) he
  push_cast at e
  linear_combination e + h

/-- Exact norm divisor criterion at the prescribed multiplier q and index u. -/
theorem exact (hp : p%4 = 1) (hq : q.Prime) (h4 : q%4 = 3)
    (hj : J(q | p) = -1) (hc : p.Coprime (4*q*u)) (hu : 0 < u) :
    Odd (support p q u).card ↔ ∃ s : ℕ, s ∣ p^2+4*q*u^2 ∧ 4*q*u ∣ s+p := by
  rw [parity hp hq h4 hj hc hu,mem (by omega : 0 < p) hu]
  constructor
  · rintro ⟨s,a,hs,he,ha⟩
    obtain ⟨k,rfl⟩ := (ZMod.natCast_eq_zero_iff a q).mp ha
    exact ⟨s,hs,k,by rw [he]; ring⟩
  · rintro ⟨s,hs,k,he⟩
    exact ⟨s,q*k,hs,by rw [he]; ring,by simp⟩

/-- An odd support supplies the original norm witness. -/
theorem of_odd (hp : p.Prime) (hp4 : p%4 = 1) (hq : q.Prime) (h4 : q%4 = 3)
    (hl : 11 ≤ q) (hj : J(q | p) = -1) (hu : 0 < u)
    (hb : 4*q*u < p) (ho : Odd (support p q u).card) :
    NormDivisor.Match p := by
  have hc := Nat.coprime_of_lt_prime (show 4*q*u ≠ 0 by positivity) hb hp
  obtain ⟨s,hs,he⟩ := (exact hp4 hq h4 hj hc hu).mp ho
  exact ⟨q,u,s,hl,hj,hu,hb,hs,he⟩

private theorem image_card_eq {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b ↔ g a = g b) :
    (S.image f).card = (S.image g).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S _ ih =>
    have hi := ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy))
    have hm : f a ∈ S.image f ↔ g a ∈ S.image g := by
      rw [Finset.mem_image,Finset.mem_image]
      exact exists_congr fun b => and_congr_right fun hb =>
        h b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self ..)
    rw [Finset.image_insert,Finset.image_insert]
    by_cases ha : f a ∈ S.image f
    · rwa [Finset.insert_eq_of_mem ha,Finset.insert_eq_of_mem (hm.mp ha)]
    · rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem (mt hm.mpr ha),hi]

/-- The quotient encoding counts precisely the original divisor classes. -/
theorem card_eq (p q : ℕ) (hu : 0 < u) :
    (support p q u).card = (((p^2+4*q*u^2).divisors.filter
      (fun s => 4*u ∣ s+p)).image (fun s => s%(4*q*u))).card := by
  apply image_card_eq
  intro s hs w hw
  have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hs).2
  have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hw).2
  rw [ZMod.natCast_eq_natCast_iff]
  change _ ↔ s ≡ w [MOD 4*q*u]
  rw [show 4*q*u = 4*u*q by ring]
  constructor
  · intro h
    have hh := h.mul_left' (4*u)
    rw [h1,h2] at hh
    exact Nat.ModEq.add_right_cancel' p hh
  · intro h
    apply Nat.ModEq.mul_left_cancel' (show 4*u ≠ 0 by positivity)
    rw [h1,h2]
    exact h.add_right p

/-- At u = 1 this is the parity test for the 3 mod 4 divisor support. -/
theorem one (hp : p%4 = 1) (hq : q.Prime) (h4 : q%4 = 3)
    (hj : J(q | p) = -1) (hc : p.Coprime (4*q)) :
    Odd (((p^2+4*q).divisors.filter (fun s => s%4 = 3)).image (fun s => s%(4*q))).card ↔
    ∃ s : ℕ, s ∣ p^2+4*q ∧ 4*q ∣ s+p := by
  have h := exact hp hq h4 hj (show p.Coprime (4*q*1) by simpa) (by decide)
  rw [card_eq p q (by decide : 0 < 1)] at h
  have he : (fun s : ℕ => 4 ∣ s+p) = (fun s => s%4 = 3) := by
    funext s
    exact propext (by omega)
  simpa only [one_pow,mul_one,he] using h

end ESC.NormParity
