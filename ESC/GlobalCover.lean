module

public import ESC.GlobalII
public import ESC.Linear

@[expose] public section

/-! Simultaneous restrictions from every primitive linear form of negative sign. -/
namespace ESC.GlobalCover

open scoped NumberTheorySymbols

abbrev Direction := ℕ × ℕ

def form (p : ℕ) (x : Direction) := x.1*p+x.2

def level (A : ℕ) (x : Direction) := A^2*x.2/x.1

structure Window (A L W : ℕ) (x : Direction) : Prop where
  pos : 0 < x.1
  bound : x.1 ≤ A
  reduced : x.1.Coprime x.2
  lo : L ≤ level A x
  hi : level A x ≤ L + W

/-- A prime is unavailable if it participates in a hit at *any* positive pair. -/
def Available (p q : ℕ) : Prop :=
  ∀ a u c : ℕ, 0 < a → 0 < u → q*c ∣ a*p+u → ¬ 4*u*a ∣ q*c+1

variable {A L W p q M : ℕ} {x y : Direction}

theorem gap (hx : Window A L W x) (hy : Window A L W y)
    (h1 : q ∣ form p x) (h2 : q ∣ form p y) (hlt : x.2*y.1 < y.2*x.1) :
    level A x + q ≤ level A y := by
  have hd : q ∣ y.2*x.1 - x.2*y.1 := by
    rw [show y.2*x.1 - x.2*y.1 = form p y*x.1 - form p x*y.1 by
      unfold form
      rw [add_mul,add_mul, show y.1*p*x.1 = x.1*p*y.1 by ring, Nat.add_sub_add_left]]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
  have hδ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  have he : x.2*y.1 + q ≤ y.2*x.1 := by omega
  have hb : y.1*x.1 ≤ A^2 := by rw [sq]; exact Nat.mul_le_mul hy.bound hx.bound
  unfold level
  apply (Nat.le_div_iff_mul_le hy.pos).mpr
  apply Nat.le_of_mul_le_mul_right _ hx.pos
  linarith only [Nat.mul_le_mul_right y.1 (Nat.div_mul_le_self (A^2*x.2) x.1),
    Nat.mul_le_mul_left (A^2) he, Nat.mul_le_mul_left q hb]

private theorem apart (hx : Window A L W x) (hy : Window A L W y)
    (hq : 0 < q) (h1 : q ∣ form p x) (h2 : q ∣ form p y)
    (he : (level A x-L)/q = (level A y-L)/q) : x.2*y.1 ≤ y.2*x.1 := by
  by_contra! hlt
  have g := gap hy hx h2 h1 hlt
  have hl := Nat.mul_div_le (level A y-L) q
  have hh := Nat.lt_mul_div_succ (level A x-L) hq
  rw [he,mul_add,mul_one] at hh
  have := hy.lo
  omega

theorem same_bin (hx : Window A L W x) (hy : Window A L W y)
    (hq : 0 < q) (h1 : q ∣ form p x) (h2 : q ∣ form p y)
    (he : (level A x-L)/q = (level A y-L)/q) : x = y := by
  have hc := le_antisymm (apart hx hy hq h1 h2 he) (apart hy hx hq h2 h1 he.symm)
  have h : x.1 = y.1 := Nat.dvd_antisymm
    (hx.reduced.dvd_of_dvd_mul_left ⟨y.2,by rw [hc,mul_comm]⟩)
    (hy.reduced.dvd_of_dvd_mul_left ⟨x.2,by rw [← hc,mul_comm]⟩)
  exact Prod.ext h (Nat.eq_of_mul_eq_mul_right hx.pos (by rwa [← h] at hc))

/-- The same prime may be charged at most once in each bin of width q. -/
theorem count {S : Finset Direction} {Q : Finset ℕ}
    (hw : ∀ x ∈ S, Window A L W x)
    (hc : ∀ x ∈ S, ∃ q ∈ Q, 0 < q ∧ q ∣ form p x) :
    S.card ≤ ∑ q ∈ Q, (W/q+1) := by
  classical
  have hc' : ∀ x, ∃ q : ℕ, x ∈ S → q ∈ Q ∧ 0 < q ∧ q ∣ form p x := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨q,hq,ho,hd⟩ := hc x h
      exact ⟨q,fun _ => ⟨hq,ho,hd⟩⟩
    exact ⟨0,fun hx => (h hx).elim⟩
  choose f hf using hc'
  let cells := Q.sigma (fun q => Finset.range (W/q+1))
  let put (x : Direction) : Σ _ : ℕ, ℕ := ⟨f x,(level A x-L)/f x⟩
  suffices S.card ≤ cells.card by simpa [cells, Finset.card_sigma] using this
  apply Finset.card_le_card_of_injOn put
  · intro x hx
    apply Finset.mem_sigma.mpr
    refine ⟨(hf x hx).1, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    have := (hw x hx).hi
    exact Nat.div_le_div_right (show level A x-L ≤ W by omega)
  · intro x hx y hy he
    have ha := (hf x hx).2
    have hb := (hf y hy).2
    have hxy : f x = f y := congrArg Sigma.fst he
    rw [← hxy] at hb
    apply same_bin (hw x hx) (hw y hy) ha.1 ha.2 hb.2
    have he' := congrArg (fun z : Σ _ : ℕ, ℕ => z.snd) he
    simpa only [put, ← hxy] using he'

/-- Under complete failure every window is covered by globally unrepairable
negative primes. Q need only contain such prime factors of the indicated forms. -/
theorem obstruction (hp : (4*M+1).Prime) (hm : M%3=0) (hn : ¬ QuickII M)
    {S : Finset Direction} {Q : Finset ℕ}
    (hw : ∀ x ∈ S, Window A L W x)
    (hs : ∀ x ∈ S, J(x.2 | 4*M+1) = -1)
    (hc : ∀ x ∈ S, ∀ q : ℕ, q.Prime → q ∣ form (4*M+1) x →
      J(q | 4*M+1) = -1 → Available (4*M+1) q → q ∈ Q) :
    S.card ≤ ∑ q ∈ Q, (W/q+1) := by
  apply count (p:=4*M+1) hw
  intro x hx
  have hj : J(form (4*M+1) x | 4*M+1) = -1 := by
    rw [← hs x hx]
    apply jacobiSym.mod_left'
    unfold form
    push_cast
    simp
  have hpos : 0 < form (4*M+1) x := Nat.add_pos_left (Nat.mul_pos (hw x hx).pos hp.pos) _
  obtain ⟨q,hq,hd,hneg⟩ := GlobalII.negative_prime hpos hj
  refine ⟨q,hc x hx q hq hd hneg ?_,hq.pos,hd⟩
  intro a u c ha hu hdiv hmod
  exact hn (Linear.quick_of_divisor hp hm hu ha hdiv hmod)

/-- Finite certification of availability. The original dual index need not be
bounded, so transfer it to a fixed denominator and retain the exact multiplier. -/
theorem available_of_rows
    (ha : ∀ j r h : ℕ, 0 < j → j ≤ M → Transfer.FixedAt M j r →
      M+j+r = (4*j-1)*h → ¬ q ∣ 4*h-1) :
    Available (4*M+1) q := by
  rintro a u c ha' hu hdiv ⟨k,hk⟩
  have h : 0 < u*a*k := by
    have : 4*(u*a*k) = q*c+1 := by rw [hk]; ring
    omega
  have e : 4*(u*a*k)-1 = q*c := by
    rw [show 4*(u*a*k) = q*c+1 by rw [hk]; ring]
    omega
  have hit : Transfer.DualAt M (u*a*k) (u^2*k) := by
    refine ⟨⟨a^2*k,by ring⟩,?_⟩
    rw [e]
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_refl (q*c)) (4*M+1))).mp
    rw [show 4*M+1+4*(u^2*k)+q*c*(4*M+1) = (a*(4*M+1)+u)*(4*u*k) by
      linarith only [congrArg (· * (4*M+1)) hk]]
    exact dvd_mul_of_dvd_left hdiv _
  obtain ⟨j,hj,hb,hf,he,_⟩ := Transfer.dual_to_fixed h hit
  exact ha j _ _ hj hb hf he (by rw [e]; exact dvd_mul_right ..)

end ESC.GlobalCover
