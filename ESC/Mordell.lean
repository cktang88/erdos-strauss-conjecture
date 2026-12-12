module

public import ESC.Basic

@[expose] public section

/-!
# Exact divisor tests for the three smallest admissible denominators

Use pairs of divisors of n*x to prove the sufficient direction of each
test. For the converse a solution forces a divisor of (n*x)² in a forbidden
class. This works for arbitrary positive n, including composite inputs.
See research/Mordell.md for the derivation and literature.
-/

namespace ESC

/-- A solution with the specified denominator x = (n+t)/4. -/
def AtOffset (n t : ℕ) : Prop :=
  ∃ x y z : ℕ, n + t = 4 * x ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Eqn n x y z

theorem AtOffset.sol {n t : ℕ} (h : AtOffset n t) : Sol n := by
  obtain ⟨x, y, z, _, hx, hy, hz, he⟩ := h
  exact ⟨x, y, z, hx, hy, hz, he⟩

/-- A multiplicative restriction on all divisors, including the number itself. -/
def Confined3 (b : ℕ) : Prop := ∀ d, d ∣ b → d % 3 = 1

/-- Every divisor is a nonzero square modulo 7. -/
def Confined7 (b : ℕ) : Prop := ∀ d, d ∣ b → d % 7 ∈ [1, 2, 4]

def EarlyResidual (n : ℕ) : Prop :=
  Mordell n ∧ Confined3 (n * ((n+3)/4)) ∧ Confined7 (n * ((n+7)/4))

private theorem split_eqn {n x y z t : ℕ} (hx : n + t = 4 * x) :
    Eqn n x y z ↔ t*y*z = n*x*(y+z) := by
  unfold Eqn
  rw [← hx, Nat.add_mul, Nat.add_mul, Nat.mul_add n, ← Nat.mul_add x, ← Nat.mul_assoc,
    Nat.mul_assoc n y z, Nat.add_comm (n * (y*z)), Nat.add_right_cancel_iff]

/-- Rav's two-fraction construction in the cleared-denominator equation. -/
theorem atOffset_of_pair {n t x u v : ℕ} (hn : 0 < n) (hx : n + t = 4*x)
    (hu : u ∣ n*x) (hv : v ∣ n*x) (ht : t ∣ u+v) : AtOffset n t := by
  have hxp : 0 < x := by omega
  have hb := Nat.mul_pos hn hxp
  have hp := Nat.pos_of_dvd_of_pos hu hb
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs⟩ := hv
  obtain ⟨m, hm⟩ := ht
  have hrp : 0 < r := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left r u) (hr ▸ hb)
  have hsp : 0 < s := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left s v) (hs ▸ hb)
  have hmp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left m t) (by omega)
  refine ⟨x, r*m, s*m, hx, hxp, Nat.mul_pos hrp hmp, Nat.mul_pos hsp hmp,
    (split_eqn hx).mpr ?_⟩
  calc
    t*(r*m)*(s*m) = (t*m)*(r*s*m) := by ac_rfl
    _ = (u+v)*(r*s*m) := by rw [hm]
    _ = (u*r)*(s*m)+(v*s)*(r*m) := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
    _ = n*x*(r*m+s*m) := by rw [← hr, ← hs, Nat.mul_add, Nat.add_comm]

private theorem forbidden_divisor {n t : ℕ} (hn : 0 < n) (h : AtOffset n t) :
    let b := n * ((n+t)/4)
    ∃ d, d ∣ b*b ∧ t ∣ b+d := by
  obtain ⟨x, y, z, hxt, hx, hy, hz, hxyz⟩ := h
  have hx' : (n+t)/4 = x := by omega
  rw [hx']
  let b := n*x
  have hb : 0 < b := Nat.mul_pos hn hx
  have he : t*y*z = b*y + b*z := by
    rw [(split_eqn hxt).mp hxyz, Nat.mul_add]
  have hle : b ≤ t*y := by
    have : b*z < t*y*z := by rw [he]; exact Nat.lt_add_of_pos_left (Nat.mul_pos hb hy)
    exact Nat.le_of_lt ((Nat.mul_lt_mul_right hz).mp this)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hdz : d*z = b*y := by
    rw [hd, Nat.add_mul, Nat.add_comm] at he
    exact Nat.add_right_cancel he
  refine ⟨d, (Nat.dvd_add_iff_left (Nat.dvd_mul_right d b)).mpr ?_, ⟨y, hd.symm⟩⟩
  calc
    d ∣ d*(t*z) := Nat.dvd_mul_right _ _
    _ = t*(d*z) := by ac_rfl
    _ = t*(b*y) := by rw [hdz]
    _ = (t*y)*b := by ac_rfl
    _ = b*b+d*b := by rw [hd, Nat.add_mul]

/-- The first admissible offset for n ≡ 1 mod 4 fails exactly under confinement. -/
theorem no_offset_three_iff {n : ℕ} (hn : 0 < n) (h4 : n % 4 = 1) :
    ¬ AtOffset n 3 ↔ Confined3 (n * ((n+3)/4)) := by
  let x := (n+3)/4
  have hx : n+3 = 4*x := by unfold x; omega
  constructor
  · intro fail d hd
    by_cases h0 : d % 3 = 0
    · exact False.elim (fail (atOffset_of_pair hn hx hd hd (Nat.dvd_of_mod_eq_zero (by omega))))
    by_contra h1
    exact fail (atOffset_of_pair hn hx (Nat.one_dvd _) hd (Nat.dvd_of_mod_eq_zero (by omega)))
  · intro hall sol
    obtain ⟨d, hd, ht⟩ := forbidden_divisor hn sol
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    have hs := Nat.mod_eq_zero_of_dvd ht
    rw [Nat.add_mod, hall _ (Nat.dvd_refl _), Nat.mul_mod, hall u hu, hall v hv] at hs
    contradiction

private theorem product_seven {a b : ℕ} (ha : a % 7 ∈ [1,2,4]) (hb : b % 7 ∈ [1,2,4]) :
    (a*b) % 7 ∈ [1,2,4] := by
  rw [Nat.mul_mod]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with h | h | h <;> rcases hb with k | k | k <;> rw [h,k] <;> decide

/-- At offset seven, the automatic factor 2 of x turns each nonresidue
divisor into a pair with sum divisible by 7. No primality is required. -/
theorem no_offset_seven_iff {n : ℕ} (hn : 0 < n) (h8 : n % 8 = 1) :
    ¬ AtOffset n 7 ↔ Confined7 (n * ((n+7)/4)) := by
  let x := (n+7)/4
  have hx : n+7 = 4*x := by unfold x; omega
  have h2 : 2 ∣ n*x := Nat.dvd_mul_left_of_dvd (by unfold x; omega) _
  constructor
  · intro fail d hd
    by_contra h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    apply fail
    rcases (by omega : d % 7 = 0 ∨ d % 7 = 6 ∨ d % 7 = 5 ∨ d % 7 = 3) with h0 | h6 | h5 | h3
    · exact atOffset_of_pair hn hx hd hd (Nat.dvd_of_mod_eq_zero (by omega))
    · exact atOffset_of_pair hn hx (Nat.one_dvd _) hd (Nat.dvd_of_mod_eq_zero (by omega))
    · exact atOffset_of_pair hn hx h2 hd (Nat.dvd_of_mod_eq_zero (by omega))
    by_cases he : 2 ∣ d
    · obtain ⟨e, rfl⟩ := he
      exact atOffset_of_pair hn hx h2 (Nat.dvd_trans (Nat.dvd_mul_left e 2) hd)
        (Nat.dvd_of_mod_eq_zero (by omega))
    · have h2d : 2*d ∣ n*x := by
        obtain ⟨k, hk⟩ := hd
        change n*x = d*k at hk
        rw [hk] at h2 ⊢
        have hk2 : 2 ∣ k := by
          have h := Nat.mod_eq_zero_of_dvd h2
          rw [Nat.mul_mod, show d%2 = 1 by omega, Nat.one_mul, Nat.mod_mod] at h
          exact Nat.dvd_of_mod_eq_zero h
        rw [Nat.mul_comm 2 d]
        exact Nat.mul_dvd_mul_left d hk2
      exact atOffset_of_pair hn hx (Nat.one_dvd _) h2d (Nat.dvd_of_mod_eq_zero (by omega))
  · intro hall sol
    obtain ⟨d, hd, ht⟩ := forbidden_divisor hn sol
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    have h1 := product_seven (hall u hu) (hall v hv)
    have h2' := hall _ (Nat.dvd_refl _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2'
    omega

private theorem crt_mordell {n : ℕ} (h8 : n % 8 = 1) (h3 : n % 3 = 1)
    (h5 : n % 5 = 1 ∨ n % 5 = 4) (h7 : n % 7 ∈ [1,2,4]) : Mordell n := by
  have h120 : n % 120 = 1 ∨ n % 120 = 49 := by omega
  unfold Mordell
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h7 ⊢
  clear h8 h3 h5
  omega

/-- The two first possible denominators are ⌊n/4⌋+1 and ⌊n/4⌋+2.
Exactly the inputs passing the enhanced sieve fail at both of them. -/
theorem earlyResidual_iff_no_small_offset {n : ℕ} (hn : 0 < n) :
    EarlyResidual n ↔ ∀ t : ℕ, 0 < t → t ≤ 8 → ¬ AtOffset n t := by
  constructor
  · rintro ⟨hm,c3,c7⟩ t ht ht' h
    have h8 : n % 8 = 1 := by
      unfold Mordell at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
    have h4 : n % 4 = 1 := by omega
    have hx : 4 ∣ n+t := by
      obtain ⟨x, y, z, hx, _⟩ := h
      exact ⟨x, hx⟩
    rcases (by omega : t = 3 ∨ t = 7) with rfl | rfl
    · exact (no_offset_three_iff hn h4).mpr c3 h
    · exact (no_offset_seven_iff hn h8).mpr c7 h
  · intro fail
    have h4 : n % 4 = 1 := by
      by_contra h4
      rcases (by omega : n % 4 = 3 ∨ n % 4 = 2 ∨ n % 4 = 0) with h | h | h
      · exact fail 1 (by decide) (by decide)
          (atOffset_of_pair (x := (n+1)/4) hn (by omega)
            (Nat.one_dvd _) (Nat.one_dvd _) (Nat.one_dvd _))
      · exact fail 2 (by decide) (by decide)
          (atOffset_of_pair (x := (n+2)/4) hn (by omega)
            (Nat.one_dvd _) (Nat.one_dvd _) (by decide))
      · have hd := Nat.dvd_mul_right_of_dvd (by omega : 2 ∣ n) ((n+4)/4)
        exact fail 4 (by decide) (by decide)
          (atOffset_of_pair hn (by omega) hd hd (by decide))
    have c3 := (no_offset_three_iff hn h4).mp (fail 3 (by decide) (by decide))
    have h3 := c3 n (Nat.dvd_mul_right _ _)
    have h8 : n % 8 = 1 := by
      by_contra h8
      have hd : 2 ∣ (n+3)/4 := by omega
      have bad := c3 2 (Nat.dvd_mul_left_of_dvd hd _)
      contradiction
    have c7 := (no_offset_seven_iff hn h8).mp (fail 7 (by decide) (by decide))
    have h7 := c7 n (Nat.dvd_mul_right _ _)
    refine ⟨crt_mordell h8 h3 ?_ h7, c3, c7⟩
    by_contra h5
    rcases (by omega : 5 ∣ n ∨ n % 5 = 2 ∨ n % 5 = 3) with h | h | h
    · have bad := c3 5 (Nat.dvd_mul_right_of_dvd h _)
      contradiction
    · have h : 5 ∣ (n+3)/4 := by omega
      have bad := c3 5 (Nat.dvd_mul_left_of_dvd h _)
      contradiction
    · have h : 5 ∣ (n+7)/4 := by omega
      have bad := c7 5 (Nat.dvd_mul_left_of_dvd h _)
      exact (by decide : 5 % 7 ∉ [1,2,4]) bad

/-- Any failure must survive two full divisor tests, beyond the 840 sieve. -/
theorem earlyResidual_of_not_sol {n : ℕ} (hn : 2 ≤ n) (hs : ¬ Sol n) : EarlyResidual n :=
  (earlyResidual_iff_no_small_offset (by omega : 0 < n)).mpr (fun _ _ _ h => hs h.sol)

/-- The classical six-class sieve, valid for composite inputs too. -/
theorem sol_of_not_mordell_nat {n : ℕ} (hn : 2 ≤ n) (hm : ¬ Mordell n) : Sol n := by
  by_contra hs
  exact hm (earlyResidual_of_not_sol hn hs).1

theorem sol_of_not_mordell {p : ℕ} (hp : p.Prime) (hm : ¬ Mordell p) : Sol p :=
  sol_of_not_mordell_nat hp.two_le hm


/-- At a prime offset, the divisor pair is necessary too. If t divides
n*x, the pair (t,t) suffices without any cancellation. -/
theorem atOffset_iff_pair_of_prime {n t x : ℕ} (hn : 0 < n) (hx : n+t = 4*x)
    (ht : t.Prime) :
    AtOffset n t ↔ ∃ u v, u ∣ n*x ∧ v ∣ n*x ∧ t ∣ u+v := by
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := forbidden_divisor hn h
    have hx' : (n+t)/4 = x := by omega
    rw [hx'] at hd he
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨w, hw⟩ := hv
    rw [hw, Nat.mul_comm u v, ← Nat.mul_add] at he
    rcases ht.dvd_mul.mp he with htv | hwu
    · have hd := Nat.dvd_trans htv (show v ∣ n*x from ⟨w, hw⟩)
      exact ⟨t,t,hd,hd,Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _)⟩
    · exact ⟨w,u,⟨v,hw.trans (Nat.mul_comm ..)⟩,hu,hwu⟩
  · rintro ⟨u,v,hu,hv,he⟩
    exact atOffset_of_pair hn hx hu hv he

/-- All divisor residues must fit the *same* list. -/
def Fits11 (b : ℕ) (L : List ℕ) : Prop := ∀ d, d ∣ b → d % 11 ∈ L

def Confined11 (b : ℕ) : Prop :=
  Fits11 b [1,3,4,5,9] ∨ Fits11 b [1,2,4] ∨ Fits11 b [1,3,6] ∨ Fits11 b [1,2,6]

def ThirdResidual (n : ℕ) : Prop :=
  EarlyResidual n ∧ Confined11 (n * ((n+11)/12))

private def Compatible11 (a b : ℕ) : Prop :=
  ¬ 11 ∣ a+b ∧ ¬ 11 ∣ 3*a+b ∧ ¬ 11 ∣ a+3*b

private def check11 (a b : ℕ) : Bool :=
  (a+b)%11 != 0 && (3*a+b)%11 != 0 && (a+3*b)%11 != 0

private theorem check11_iff {a b : ℕ} :
    check11 (a%11) (b%11) = true ↔ Compatible11 a b := by
  have m (u : ℕ) : (3 * (u%11)) % 11 = (3*u) % 11 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have s : (a%11 + b%11)%11 = (a+b)%11 := (Nat.add_mod ..).symm
  have l : (3*(a%11) + b%11)%11 = (3*a+b)%11 := by
    rw [Nat.add_mod, Nat.mod_mod, m, ← Nat.add_mod]
  have r : (a%11 + 3*(b%11))%11 = (a+3*b)%11 := by
    rw [Nat.add_mod, Nat.mod_mod, m, ← Nat.add_mod]
  simp only [check11, Bool.and_eq_true, bne_iff_ne, s, l, r, Compatible11,
    Nat.dvd_iff_mod_eq_zero, and_assoc, ne_eq]

private theorem fit_of_compatible {b : ℕ}
    (h : ∀ a c, a ∣ b → c ∣ b → Compatible11 a c) : Confined11 b := by
  have table : ∀ d ∈ List.range 11, check11 1 d → check11 d d →
      (check11 2 d → check11 6 d → d ∈ [1,2,6]) ∧
      (check11 2 d → d ≠ 6 → d ∈ [1,2,4]) ∧
      (d ≠ 2 → check11 6 d → d ∈ [1,3,6]) ∧
      (d ≠ 2 → d ≠ 6 → d ∈ [1,3,4,5,9]) := by
    simp +decide [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by rfl]
  have ok := fun a c (ha : a ∣ b) (hc : c ∣ b) => check11_iff.mpr (h a c ha hc)
  have row := fun d (hd : d ∣ b) => table (d % 11) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (ok 1 d (Nat.one_dvd _) hd) (ok d d hd hd)
  by_cases h2 : ∃ a, a ∣ b ∧ a % 11 = 2
  · obtain ⟨a,ha,ha'⟩ := h2
    have c2 (d) (hd : d ∣ b) : check11 2 (d%11) := ha' ▸ ok a d ha hd
    by_cases h6 : ∃ c, c ∣ b ∧ c % 11 = 6
    · obtain ⟨c,hc,hc'⟩ := h6
      exact Or.inr (Or.inr (Or.inr (fun d hd => (row d hd).1 (c2 d hd) (hc' ▸ ok c d hc hd))))
    · exact Or.inr (Or.inl (fun d hd => (row d hd).2.1 (c2 d hd) (fun e => h6 ⟨d,hd,e⟩)))
  · by_cases h6 : ∃ c, c ∣ b ∧ c % 11 = 6
    · obtain ⟨c,hc,hc'⟩ := h6
      exact Or.inr (Or.inr (Or.inl (fun d hd => (row d hd).2.2.1
        (fun e => h2 ⟨d,hd,e⟩) (hc' ▸ ok c d hc hd))))
    · exact Or.inl (fun d hd => (row d hd).2.2.2 (fun e => h2 ⟨d,hd,e⟩) (fun e => h6 ⟨d,hd,e⟩))

private theorem compatible_of_fit {b : ℕ} (h : Confined11 b) {a c : ℕ}
    (ha : a ∣ b) (hc : c ∣ b) : Compatible11 a c := by
  apply check11_iff.mp
  have lift (L : List ℕ) (hL : Fits11 b L)
      (exactL : ∀ i ∈ L, ∀ j ∈ L, check11 i j = true) :=
    exactL _ (hL a ha) _ (hL c hc)
  rcases h with h | h | h | h <;> exact lift _ h (by simp +decide)

private theorem div3_cases {a b : ℕ} (ha : a ∣ 3*b) :
    ∃ d, d ∣ b ∧ (a = d ∨ a = 3*d) := by
  obtain ⟨c,d,hc,hd,rfl⟩ := Nat.dvd_mul.mp ha
  refine ⟨d, hd, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hc with rfl | rfl <;> simp

private theorem fit_iff_no_pair (b : ℕ) :
    Confined11 b ↔ ¬ ∃ u v, u ∣ 3*b ∧ v ∣ 3*b ∧ 11 ∣ u+v := by
  constructor
  · rintro h ⟨u,v,hu,hv,hs⟩
    obtain ⟨a,ha,ha'⟩ := div3_cases hu
    obtain ⟨c,hc,hc'⟩ := div3_cases hv
    have h' := compatible_of_fit h ha hc
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact h'.1 hs
    · exact h'.2.2 hs
    · exact h'.2.1 hs
    · rw [← Nat.mul_add] at hs
      exact h'.1 (((show Nat.Prime 11 by decide).dvd_mul.mp hs).resolve_left (by decide))
  · intro no
    apply fit_of_compatible
    intro a c ha hc
    have ha' := Nat.dvd_mul_left_of_dvd ha 3
    have hc' := Nat.dvd_mul_left_of_dvd hc 3
    exact ⟨fun e => no ⟨_,_,ha',hc',e⟩,
           fun e => no ⟨_,_,Nat.mul_dvd_mul_left 3 ha,hc',e⟩,
           fun e => no ⟨_,_,ha',Nat.mul_dvd_mul_left 3 hc,e⟩⟩

/-- Strip one guaranteed factor 3 from x. Pair incompatibility on the remaining
divisors is equivalent to membership in one of four lists of residues. -/
theorem no_offset_eleven_iff {n : ℕ} (hn : 0 < n) (h12 : n % 12 = 1) :
    ¬ AtOffset n 11 ↔ Confined11 (n * ((n+11)/12)) := by
  have hx : n+11 = 4*(3*((n+11)/12)) := by omega
  rw [atOffset_iff_pair_of_prime hn hx (by decide), Nat.mul_left_comm n 3, fit_iff_no_pair]

/-- A single exact test for the first three admissible denominators. -/
theorem thirdResidual_iff_no_small_offset {n : ℕ} (hn : 0 < n) :
    ThirdResidual n ↔ ∀ t : ℕ, 0 < t → t ≤ 12 → ¬ AtOffset n t := by
  have mod12 (he : EarlyResidual n) : n % 12 = 1 := by
    have hm := he.1
    unfold Mordell at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  constructor
  · rintro ⟨he,c11⟩ t hlo hhi sol
    by_cases ht : t ≤ 8
    · exact (earlyResidual_iff_no_small_offset hn).mp he t hlo ht sol
    have h12 := mod12 he
    have hx : 4 ∣ n+t := by
      obtain ⟨x,y,z,hx,_⟩ := sol
      exact ⟨x,hx⟩
    obtain rfl : t = 11 := by omega
    exact (no_offset_eleven_iff hn h12).mpr c11 sol
  · intro h
    have he := (earlyResidual_iff_no_small_offset hn).mpr (fun t hl hu => h t hl (by omega))
    exact ⟨he,(no_offset_eleven_iff hn (mod12 he)).mp (h 11 (by decide) (by decide))⟩

theorem thirdResidual_of_not_sol {n : ℕ} (hn : 2 ≤ n) (hs : ¬ Sol n) : ThirdResidual n :=
  (thirdResidual_iff_no_small_offset (by omega : 0 < n)).mpr (fun _ _ _ h => hs h.sol)

end ESC
