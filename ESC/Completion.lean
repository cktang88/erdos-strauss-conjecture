module

public import ESC.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Exact completion at a prescribed denominator

For general inputs we use both factors of `(n*x)^2`. For odd primes it
suffices to test divisors of `x^2` against two residues. See
`research/Completion.md` for the references and the search interpretation.
-/

namespace ESC

/-- The first denominator is prescribed. The other two can be in either order. -/
def Completes (n x : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ Eqn n x y z

private theorem residual_eq {n x y z a : ℕ} (ha : a + n = 4*x) :
    Eqn n x y z ↔ a*y*z = (n*x)*(y+z) := by
  unfold Eqn
  rw [← ha, add_mul, add_mul,
    show n * (x*y + x*z + y*z) = (n*x)*(y+z) + n*y*z by ring]
  exact add_left_inj _

private theorem residual_pos {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (h : Eqn n x y z) : n < 4*x := by
  apply Nat.lt_of_mul_lt_mul_right (a := y*z)
  unfold Eqn at h
  rw [← mul_assoc (4*x), h, mul_add]
  exact Nat.lt_add_of_pos_left (by positivity)

private theorem pair_of_residual {a b y z : ℕ}
    (hy : 0 < y) (hz : 0 < z) (h : a*y*z = b*(y+z)) :
    ∃ d e, d*e = b*b ∧ a*y = d+b ∧ a*z = e+b := by
  have h₁ : b ≤ a*y := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [h, mul_add]
    exact Nat.le_add_left _ _
  have h₂ : b ≤ a*z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [mul_right_comm, h, mul_add]
    exact Nat.le_add_right _ _
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h₂
  refine ⟨d, e, ?_, hd.trans (add_comm ..), he.trans (add_comm ..)⟩
  have hp : (b+d)*(b+e) = b*((b+d)+(b+e)) := by
    rw [← hd, ← he]
    calc
      _ = a * (a*y*z) := by ring
      _ = _ := by rw [h]; ring
  linarith only [hp]

private theorem residual_of_pair {a b y z d e : ℕ} (ha : 0 < a)
    (h : d*e = b*b) (hd : a*y = d+b) (he : a*z = e+b) :
    a*y*z = b*(y+z) := by
  apply Nat.mul_left_cancel ha
  calc
    _ = (a*y)*(a*z) := by ring
    _ = b*(a*y+a*z) := by rw [hd, he]; linarith only [h]
    _ = _ := by ring

/-- The full factor-pair test, with no coprimality or primality hypothesis. -/
theorem completes_iff_pair {n x : ℕ} (hn : 0 < n) (hx : 0 < x) :
    Completes n x ↔ n < 4*x ∧ ∃ d e : ℕ,
      d*e = (n*x)*(n*x) ∧ (4*x-n) ∣ d+n*x ∧ (4*x-n) ∣ e+n*x := by
  have hb := Nat.mul_pos hn hx
  constructor
  · rintro ⟨y,z,hy,hz,h⟩
    have h₀ := residual_pos hn hx hy hz h
    obtain ⟨d,e,hde,hd,he⟩ := pair_of_residual hy hz
      ((residual_eq (Nat.sub_add_cancel h₀.le)).mp h)
    exact ⟨h₀, d, e, hde, ⟨y,hd.symm⟩, ⟨z,he.symm⟩⟩
  · rintro ⟨h₀,d,e,hde,⟨y,hd⟩,⟨z,he⟩⟩
    refine ⟨y,z,?_,?_,(residual_eq (Nat.sub_add_cancel h₀.le)).mpr
      (residual_of_pair (Nat.sub_pos_of_lt h₀) hde hd.symm he.symm)⟩
    · exact Nat.pos_of_mul_pos_left (hd ▸ Nat.add_pos_right d hb : 0 < (4*x-n)*y)
    · exact Nat.pos_of_mul_pos_left (he ▸ Nat.add_pos_right e hb : 0 < (4*x-n)*z)

private theorem least_first {n : ℕ} (h : Sol n) :
    ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ x ≤ z ∧ Eqn n x y z := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  have hz' : Eqn n z x y := by unfold Eqn at *; linarith only [he]
  rcases le_total x y with hxy | hyx
  · rcases le_total x z with hxz | hzx
    · exact ⟨x,y,z,hx,hy,hz,hxy,hxz,he⟩
    · exact ⟨z,x,y,hz,hx,hy,hzx,hzx.trans hxy,hz'⟩
  · rcases le_total y z with hyz | hzy
    · refine ⟨y,x,z,hy,hx,hz,hyx,hyz,?_⟩
      unfold Eqn at *
      linarith only [he]
    · exact ⟨z,x,y,hz,hx,hy,hzy.trans hyx,hzy,hz'⟩

private theorem first_bound {n x y z : ℕ} (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≤ y) (hxz : x ≤ z) (h : Eqn n x y z) : 4*x ≤ 3*n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy hz)
  unfold Eqn at h
  rw [← mul_assoc (4*x), h, show 3*n*(y*z) = n*(y*z+y*z+y*z) by ring]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add (by rw [mul_comm x]; exact Nat.mul_le_mul_left y hxz)
      (Nat.mul_le_mul_right z hxy)) _)

/-- A bounded certificate for general inputs. The smaller factor can be used. -/
theorem sol_iff_factor {n : ℕ} (hn : 0 < n) :
    Sol n ↔ ∃ x : ℕ, n < 4*x ∧ 4*x ≤ 3*n ∧ ∃ d : ℕ,
      d ≤ n*x ∧ d ∣ (n*x)*(n*x) ∧ (4*x-n) ∣ d+n*x ∧
      (4*x-n) ∣ ((n*x)*(n*x))/d+n*x := by
  constructor
  · intro h
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,h⟩ := least_first h
    obtain ⟨h₀,d,e,hde,hd,he⟩ := (completes_iff_pair hn hx).mp ⟨y,z,hy,hz,h⟩
    refine ⟨x,h₀,first_bound hy hz hxy hxz h,?_⟩
    have step : ∀ u v : ℕ, u*v = (n*x)*(n*x) → u ≤ v →
        (4*x-n) ∣ u+n*x → (4*x-n) ∣ v+n*x →
        ∃ d : ℕ, d ≤ n*x ∧ d ∣ (n*x)*(n*x) ∧ (4*x-n) ∣ d+n*x ∧
          (4*x-n) ∣ ((n*x)*(n*x))/d+n*x := by
      intro u v huv hle hu hv
      have hu₀ : 0 < u := Nat.pos_of_mul_pos_right (by rw [huv]; positivity : 0 < u*v)
      refine ⟨u,?_,⟨v,huv.symm⟩,hu,?_⟩
      · by_contra! hlt
        have hi := Nat.mul_lt_mul_of_lt_of_lt hlt (hlt.trans_le hle)
        rw [huv] at hi
        exact lt_irrefl _ hi
      · rw [← huv, Nat.mul_div_cancel_left _ hu₀]
        exact hv
    rcases le_total d e with hle | hle
    · exact step d e hde hle hd he
    · exact step e d ((mul_comm ..).trans hde) hle he hd
  · rintro ⟨x,h₀,_,d,_,hdv,hd,he⟩
    have hx : 0 < x := by omega
    obtain ⟨y,z,hy,hz,h⟩ := (completes_iff_pair hn hx).mpr
      ⟨h₀,d,_,Nat.mul_div_cancel' hdv,hd,he⟩
    exact ⟨x,y,z,hx,hy,hz,h⟩

/-- If the residual fraction is reduced, the second divisibility condition
follows from the first one. This can fail at composite inputs without reduction. -/
theorem complementary_factor {a b d e : ℕ} (hcop : a.Coprime b)
    (hde : d*e = b*b) (hd : a ∣ d+b) : a ∣ e+b := by
  apply hcop.dvd_of_dvd_mul_left
  rw [show b*(e+b) = (d+b)*e by rw [add_mul, hde]; ring]
  exact dvd_mul_of_dvd_left hd _

private theorem prime_residual_coprime {p x : ℕ} (hp : p.Prime) (ho : 2 < p)
    (h₀ : p < 4*x) (hx : x < p) : (4*x-p).Coprime p ∧ (4*x-p).Coprime x := by
  have hpx := Nat.coprime_of_lt_prime (by omega : x ≠ 0) hx hp
  have hp₂ := Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) ho hp
  have hp₄ : p.Coprime 4 := hp₂.mul_right hp₂
  have h := hp₄.mul_right hpx
  exact ⟨(Nat.coprime_sub_self_left h₀.le).mpr h.symm,
    ((Nat.coprime_self_sub_left h₀.le).mpr h).of_dvd_right (Nat.dvd_mul_left x 4)⟩

private theorem prime_split {p x d e : ℕ} (hp : p.Prime)
    (hde : d*e = (p*x)*(p*x)) :
    ∃ c t : ℕ, c*t = x*x ∧
      ((d = p*c ∧ e = p*t) ∨ (d = p*(p*c) ∧ e = t) ∨ (e = p*(p*c) ∧ d = t)) := by
  have step : ∀ u v, u*v = (p*x)*(p*x) → p ∣ u →
      ∃ c t : ℕ, c*t = x*x ∧ ((u = p*c ∧ v = p*t) ∨ (u = p*(p*c) ∧ v = t)) := by
    rintro u v huv ⟨s,rfl⟩
    have hs : s*v = p*(x*x) := by
      apply Nat.mul_left_cancel hp.pos
      rw [← mul_assoc, huv]
      ring
    rcases hp.dvd_mul.mp (hs ▸ Nat.dvd_mul_right p _ : p ∣ s*v) with ⟨c,rfl⟩ | ⟨t,rfl⟩
    · exact ⟨c,v,Nat.mul_left_cancel hp.pos (by rw [← mul_assoc, hs]),.inr ⟨rfl,rfl⟩⟩
    · exact ⟨s,t,Nat.mul_left_cancel hp.pos (by rw [mul_left_comm, hs]),.inl ⟨rfl,rfl⟩⟩
  have h : p ∣ d*e := by rw [hde]; exact dvd_mul_of_dvd_left (Nat.dvd_mul_right p x) _
  rcases hp.dvd_mul.mp h with hd | he
  · obtain ⟨c,t,hct,h | h⟩ := step d e hde hd
    · exact ⟨c,t,hct,.inl h⟩
    · exact ⟨c,t,hct,.inr (.inl h)⟩
  · obtain ⟨c,t,hct,h | h⟩ := step e d ((mul_comm ..).trans hde) he
    · exact ⟨t,c,(mul_comm ..).trans hct,.inl h.symm⟩
    · exact ⟨c,t,hct,.inr (.inr h)⟩

private theorem typeII_residue {p x c : ℕ} (h : (4*x-p).Coprime p) :
    (4*x-p) ∣ p*c+p*x ↔ (4*x-p) ∣ c+x := by
  rw [← mul_add, h.dvd_mul_left]

private theorem typeI_residue {p x c : ℕ} (h₀ : p < 4*x)
    (hp : (4*x-p).Coprime p) (hx : (4*x-p).Coprime x) :
    (4*x-p) ∣ p*(p*c)+p*x ↔ (4*x-p) ∣ 4*c+1 := by
  rw [← mul_add, hp.dvd_mul_left,
    Nat.dvd_add_iff_right (Nat.dvd_mul_right (4*x-p) c),
    show (4*x-p)*c + (p*c+x) = x*(4*c+1) by
      rw [← add_assoc, ← add_mul, Nat.sub_add_cancel h₀.le]; ring,
    hx.dvd_mul_left]

/-- At an odd prime and a prescribed x in (p/4,p), the complete search
uses just divisors of x². The two alternatives are Type II and Type I. -/
theorem completes_iff_branch {p x : ℕ} (hp : p.Prime) (ho : 2 < p)
    (h₀ : p < 4*x) (hx : x < p) :
    Completes p x ↔ ∃ c : ℕ, c ∣ x*x ∧ ((4*x-p) ∣ c+x ∨ (4*x-p) ∣ 4*c+1) := by
  obtain ⟨h₁,h₂⟩ := prime_residual_coprime hp ho h₀ hx
  rw [completes_iff_pair hp.pos (by omega : 0 < x), and_iff_right h₀]
  constructor
  · rintro ⟨d,e,hde,hd,he⟩
    obtain ⟨c,t,hct,h⟩ := prime_split hp hde
    refine ⟨c,⟨t,hct.symm⟩,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ((typeII_residue h₁).mp hd)
    · exact .inr ((typeI_residue h₀ h₁ h₂).mp hd)
    · exact .inr ((typeI_residue h₀ h₁ h₂).mp he)
  · rintro ⟨c,⟨t,hct⟩,h | h⟩
    · have hde : (p*c)*(p*t) = (p*x)*(p*x) := by
        rw [show p*x*(p*x) = p*p*(x*x) by ring, hct]; ring
      have hd := (typeII_residue h₁).mpr h
      exact ⟨_,_,hde,hd,complementary_factor (h₁.mul_right h₂) hde hd⟩
    · have hde : (p*(p*c))*t = (p*x)*(p*x) := by
        rw [show p*x*(p*x) = p*p*(x*x) by ring, hct]; ring
      have hd := (typeI_residue h₀ h₁ h₂).mpr h
      exact ⟨_,_,hde,hd,complementary_factor (h₁.mul_right h₂) hde hd⟩

theorem sol_iff_branch {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    Sol p ↔ ∃ x : ℕ, p < 4*x ∧ 4*x ≤ 3*p ∧
      ∃ c : ℕ, c ∣ x*x ∧ ((4*x-p) ∣ c+x ∨ (4*x-p) ∣ 4*c+1) := by
  constructor
  · intro h
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,h⟩ := least_first h
    have h₀ := residual_pos hp.pos hx hy hz h
    have h₃ := first_bound hy hz hxy hxz h
    exact ⟨x,h₀,h₃,(completes_iff_branch hp ho h₀ (by omega)).mp ⟨y,z,hy,hz,h⟩⟩
  · rintro ⟨x,h₀,h₃,h⟩
    obtain ⟨y,z,hy,hz,h⟩ := (completes_iff_branch hp ho h₀ (by omega)).mpr h
    exact ⟨x,y,z,by omega,hy,hz,h⟩

/-- At primes congruent to one modulo four, the least denominator is
strictly below p/2. The proof works directly with both residual factors. -/
theorem least_lt_half {p x y z : ℕ} (hp : p.Prime) (ho : 2 < p)
    (h4 : p % 4 = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≤ y) (hxz : x ≤ z) (h : Eqn p x y z) : 2*x < p := by
  have h₀ := residual_pos hp.pos hx hy hz h
  have h₃ := first_bound hy hz hxy hxz h
  obtain ⟨h₁,h₂⟩ := prime_residual_coprime hp ho h₀ (by omega)
  obtain ⟨d,e,hde,hd,he⟩ := pair_of_residual hy hz
    ((residual_eq (Nat.sub_add_cancel h₀.le)).mp h)
  by_contra! hlarge
  have ha : 2*x < 4*x-p := by omega
  have lower : ∀ u v, x ≤ v → (4*x-p)*v = u+p*x → 2*x ≤ u := by
    intro u v hv huv
    have hineq := Nat.mul_le_mul (by omega : p+2 ≤ 4*x-p) hv
    rw [huv, add_mul] at hineq
    omega
  have typeI : ∀ c t, c*t = x*x → 2*x ≤ t → (4*x-p) ∣ p*(p*c)+p*x → False := by
    intro c t hct ht hdiv
    have hc : 2*c ≤ x := by
      apply Nat.le_of_mul_le_mul_right _ hx
      rw [show 2*c*x = c*(2*x) by ring, ← hct]
      exact Nat.mul_le_mul_left _ ht
    have hle := Nat.le_of_dvd (by omega : 0 < 4*c+1) ((typeI_residue h₀ h₁ h₂).mp hdiv)
    omega
  obtain ⟨c,t,hct,hct'⟩ := prime_split hp hde
  rcases hct' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hc := Nat.le_of_dvd (by omega : 0 < c+x)
      ((typeII_residue h₁).mp ⟨y,hd.symm⟩)
    have ht := Nat.le_of_dvd (by omega : 0 < t+x)
      ((typeII_residue h₁).mp ⟨z,he.symm⟩)
    have hi := Nat.mul_lt_mul_of_lt_of_lt (by omega : x < c) (by omega : x < t)
    rw [hct] at hi
    exact lt_irrefl _ hi
  · exact typeI c _ hct (lower _ _ hxz he) ⟨y,hd.symm⟩
  · exact typeI c _ hct (lower _ _ hxy hd) ⟨z,he.symm⟩

/-- The exact residual-prime search in the shorter window. -/
theorem sol_iff_branch_short {p : ℕ} (hp : p.Prime) (ho : 2 < p) (h4 : p % 4 = 1) :
    Sol p ↔ ∃ x : ℕ, p < 4*x ∧ 2*x < p ∧
      ∃ c : ℕ, c ∣ x*x ∧ ((4*x-p) ∣ c+x ∨ (4*x-p) ∣ 4*c+1) := by
  constructor
  · intro h
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,h⟩ := least_first h
    have h₀ := residual_pos hp.pos hx hy hz h
    have h₂ := least_lt_half hp ho h4 hx hy hz hxy hxz h
    exact ⟨x,h₀,h₂,(completes_iff_branch hp ho h₀ (by omega)).mp ⟨y,z,hy,hz,h⟩⟩
  · rintro ⟨x,h₀,h₂,h⟩
    exact (sol_iff_branch hp ho).mpr ⟨x,h₀,by omega,h⟩

/-! ## A factorization-free search

We scan three progressions of small divisors, one for Type II and two
for Type I. A scan starts at the first positive representative, even when
the target is zero modulo the step.
-/

/-- Expose the tail-recursive loop so the kernel can also reduce it
when this file is imported as a Lean module. -/
@[specialize] def anyFrom (start count : ℕ) (f : ℕ → Bool) : Bool :=
  match count with
  | 0 => false
  | n+1 => f start || anyFrom (start+1) n f

private theorem anyFrom_iff {s n : ℕ} {f : ℕ → Bool} :
    anyFrom s n f = true ↔ ∃ i, s ≤ i ∧ i < s+n ∧ f i = true := by
  induction n generalizing s with
  | zero =>
    rw [anyFrom]
    constructor
    · intro h; contradiction
    · rintro ⟨i,hi,hlt,_⟩; omega
  | succ n ih =>
    rw [anyFrom, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i,hi,hlt,h⟩)
      · exact ⟨s,le_rfl,by omega,h⟩
      · exact ⟨i,by omega,by omega,h⟩
    · rintro ⟨i,hi,hlt,h⟩
      rcases hi.eq_or_lt with heq | hne
      · exact .inl (heq.symm ▸ h)
      · exact .inr ⟨i,by omega,by omega,h⟩

private theorem anyFrom_zero {n : ℕ} {f : ℕ → Bool} :
    anyFrom 0 n f = true ↔ ∃ i < n, f i = true := by
  simp [anyFrom_iff]

/-- Test the positive integers c ≤ x with a ∣ c+r for a divisor of x². -/
def scanResidue (x a r : ℕ) : Bool :=
  anyFrom 0 (x/a+1) fun k =>
    let c := k*a + (a-r%a)
    decide (c ≤ x) && decide (c ∣ x*x)

theorem scanResidue_iff {x a r : ℕ} (hx : 0 < x) (ha : 0 < a) :
    scanResidue x a r = true ↔ ∃ c : ℕ, c ≤ x ∧ c ∣ x*x ∧ a ∣ c+r := by
  simp only [scanResidue, anyFrom_zero, Bool.and_eq_true, decide_eq_true_eq]
  have hr := Nat.mod_lt r ha
  constructor
  · rintro ⟨k,_,hle,hd⟩
    refine ⟨_,hle,hd,?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod, ← Nat.dvd_iff_mod_eq_zero,
        add_assoc, Nat.sub_add_cancel hr.le, ← Nat.succ_mul]
    exact Nat.dvd_mul_left _ _
  · rintro ⟨c,hcx,hdiv,hrc⟩
    have hc := Nat.pos_of_dvd_of_pos hdiv (Nat.mul_pos hx hx)
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod_mod, ← Nat.dvd_iff_mod_eq_zero] at hrc
    obtain ⟨k,hk⟩ := hrc
    cases k with
    | zero => simp only [mul_zero] at hk; omega
    | succ k =>
      rw [Nat.mul_succ, mul_comm a k] at hk
      refine ⟨k,Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le ha).mpr (by omega)),?_⟩
      rw [show k*a+(a-r%a) = c by omega]
      exact ⟨hcx,hdiv⟩

private theorem typeI_offset {a c : ℕ} (ha : a % 4 = 3) :
    a ∣ 4*c+1 ↔ a ∣ c+(a+1)/4 := by
  have h : a.Coprime 4 := by
    have h₂ : a.Coprime 2 := Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
    exact h₂.mul_right h₂
  rw [← h.dvd_mul_left (n := c+(a+1)/4), mul_add, show 4*((a+1)/4) = a+1 by omega,
    show 4*c+(a+1) = a+(4*c+1) by ring, ← Nat.dvd_add_iff_right (dvd_refl a)]

/-- Type I on opposite members of one factor pair. -/
private theorem flip_typeI {p x c t : ℕ} (h₀ : p < 4*x)
    (hp : (4*x-p).Coprime p) (hx : (4*x-p).Coprime x)
    (hct : c*t = x*x) :
    (4*x-p) ∣ 4*c+1 ↔ (4*x-p) ∣ t+p*x := by
  have hde : p*(p*c)*t = p*x*(p*x) := by
    rw [show p*(p*c)*t = p*p*(c*t) by ring, hct]; ring
  rw [← typeI_residue h₀ hp hx]
  exact ⟨complementary_factor (hp.mul_right hx) hde,
    complementary_factor (hp.mul_right hx) ((mul_comm ..).trans hde)⟩

/-- Test a prescribed denominator x for primes congruent to one modulo four. -/
def testFirst (p x : ℕ) : Bool :=
  let a := 4*x-p
  scanResidue x a x || scanResidue x a ((a+1)/4) || scanResidue x a (p*x)

theorem testFirst_iff {p x : ℕ} (hp : p.Prime) (ho : 2 < p) (h4 : p % 4 = 1)
    (h₀ : p < 4*x) (hx : x < p) : testFirst p x = true ↔ Completes p x := by
  have ha := Nat.sub_pos_of_lt h₀
  have hm : (4*x-p) % 4 = 3 := by omega
  have hx₀ : 0 < x := by omega
  obtain ⟨h₁,h₂⟩ := prime_residual_coprime hp ho h₀ hx
  rw [completes_iff_branch hp ho h₀ hx]
  simp only [testFirst, Bool.or_eq_true, scanResidue_iff hx₀ ha, ← typeI_offset hm]
  constructor
  · rintro ((⟨c,_,hc,hr⟩ | ⟨c,_,hc,hr⟩) | ⟨t,_,⟨c,hct⟩,hr⟩)
    · exact ⟨c,hc,.inl hr⟩
    · exact ⟨c,hc,.inr hr⟩
    · exact ⟨c,⟨t,hct.trans (mul_comm ..)⟩,
        .inr ((flip_typeI h₀ h₁ h₂ ((mul_comm ..).trans hct.symm)).mpr hr)⟩
  · rintro ⟨c,⟨t,hct⟩,hr⟩
    rcases le_or_gt c x with hle | hgt
    · rcases hr with h | h
      · exact .inl (.inl ⟨c,hle,⟨t,hct⟩,h⟩)
      · exact .inl (.inr ⟨c,hle,⟨t,hct⟩,h⟩)
    · have ht : t ≤ x := by
        by_contra! h
        have hi := Nat.mul_lt_mul_of_lt_of_lt hgt h
        rw [hct] at hi
        exact lt_irrefl _ hi
      have ht' : t ∣ x*x := ⟨c,hct.trans (mul_comm ..)⟩
      rcases hr with h | h
      · exact .inl (.inl ⟨t,ht,ht',complementary_factor h₂ hct.symm h⟩)
      · exact .inr ⟨t,ht,ht',(flip_typeI h₀ h₁ h₂ hct.symm).mp h⟩

/-- For p = 4k+1, try x = k+1 through 2k. No input factorization is used. -/
def primeSearch (p : ℕ) : Bool :=
  anyFrom 0 (p/4) fun i => testFirst p (p/4+1+i)

theorem primeSearch_iff {p : ℕ} (hp : p.Prime) (ho : 2 < p) (h4 : p % 4 = 1) :
    primeSearch p = true ↔ Sol p := by
  rw [primeSearch, anyFrom_zero, sol_iff_branch_short hp ho h4]
  constructor
  · rintro ⟨i,hi,h⟩
    let x := p/4+1+i
    have h₀ : p < 4*x := by unfold x; omega
    have h₂ : 2*x < p := by unfold x; omega
    have hx : x < p := by omega
    exact ⟨x,h₀,h₂,(completes_iff_branch hp ho h₀ hx).mp
      ((testFirst_iff hp ho h4 h₀ hx).mp h)⟩
  · rintro ⟨x,h₀,h₂,h⟩
    refine ⟨x-(p/4+1),by omega,?_⟩
    rw [show p/4+1+(x-(p/4+1)) = x by omega]
    have hx : x < p := by omega
    exact (testFirst_iff hp ho h4 h₀ hx).mpr ((completes_iff_branch hp ho h₀ hx).mpr h)

/-! ## Bounding the number of progression steps -/

private theorem paired_sum (k m : ℕ) :
    (∑ i ∈ Finset.range (2*m+1), k/(i+1)) ≤
      k + 2*(∑ i ∈ Finset.range m, (k/2)/(i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : k/(2*m+1+1+1) ≤ k/(2*m+1+1) :=
      Nat.div_le_div_left (by omega) (by omega)
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ _ m,
      Nat.div_div_eq_div_mul, show 2*(m+1) = 2*m+1+1 by omega]
    rw [show 2*m+2+1 = 2*m+1+1+1 by omega]
    omega

private theorem harmonic_bound (k : ℕ) :
    (∑ i ∈ Finset.range k, k/(i+1)) ≤ k*(k.log2+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : 2 ≤ k
    · have h := ih (k/2) (Nat.div_lt_self (by omega) (by decide))
      rw [Nat.log2_def k, ite_eq_left hk]
      calc
        _ ≤ ∑ i ∈ Finset.range (2*(k/2)+1), k/(i+1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ ≤ _ := paired_sum k (k/2)
        _ ≤ k+2*(k/2*((k/2).log2+1)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
        _ = k+2*(k/2)*((k/2).log2+1) := by ring
        _ ≤ k+k*((k/2).log2+1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = _ := by ring
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

/-- Upper bound on the total loop lengths of all three scans over every x
before any early exit. This counts candidate slots, not bit operations. -/
theorem primeSearch_budget (k : ℕ) :
    3*(∑ i ∈ Finset.range k, ((k+1+i)/(4*(k+1+i)-(4*k+1))+1)) ≤
      3*k*(k.log2+2) := by
  have h : ∀ i ∈ Finset.range k, (k+1+i)/(4*(k+1+i)-(4*k+1))+1 ≤ k/(i+1)+1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    apply Nat.add_le_add_right
    calc
      _ ≤ 2*k/(4*(k+1+i)-(4*k+1)) := Nat.div_le_div_right (by omega)
      _ ≤ 2*k/(2*(i+1)) := Nat.div_le_div_left (by omega) (by omega)
      _ = k/(i+1) := Nat.mul_div_mul_left k _ (by decide)
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib (f := fun i => k/(i+1)) (g := fun _ => 1),
    Finset.sum_const, Finset.card_range, show k • (1 : ℕ) = k by exact Nat.mul_one _] at hh
  have hb := harmonic_bound k
  rw [show 3*k*(k.log2+2) = 3*(k*(k.log2+1)+k) by ring]
  omega

/-- A failed prescribed denominator from Liu's example. The same prime
has a solution, so this is an obstruction only at the specified x. -/
theorem completion_example_1201 : ¬ Completes 1201 303 ∧ Sol 1201 := by
  have hp : Nat.Prime 1201 := by norm_num
  rw [← testFirst_iff hp (by decide) (by decide) (by decide) (by decide),
      ← primeSearch_iff hp (by decide) (by decide)]
  decide +kernel

/-- No one of the three progressions can simply be dropped when testing
a fixed x. All three rows occur in the six remaining residue classes. -/
theorem all_scans_needed :
    (scanResidue 276 95 276, scanResidue 276 95 24, scanResidue 276 95 (1009*276))
      = (true, false, false) ∧
    (scanResidue 292 39 292, scanResidue 292 39 10, scanResidue 292 39 (1129*292))
      = (false, true, false) ∧
    (scanResidue 304 207 304, scanResidue 304 207 52, scanResidue 304 207 (1009*304))
      = (false, false, true) := by
  decide +kernel

end ESC
