module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! Exact classification of the factor lists missing either target modulo 44.
The input consists of the actual prime factors of the quotient by 15. -/
namespace ESC.ExceptionLists

/-- Exposed for kernel reduction of the finite transition certificates below. -/
def place (r : ℕ) : List ℕ → List ℕ
  | [] => [r]
  | s :: rs => if r ≤ s then r :: s :: rs else s :: place r rs

theorem place_eq (r : ℕ) (rs : List ℕ) :
    place r rs = List.orderedInsert (· ≤ ·) r rs := by
  induction rs <;> simp_all [place]

private theorem perm_place (r : ℕ) (rs : List ℕ) : (place r rs).Perm (r :: rs) :=
  place_eq r rs ▸ List.perm_orderedInsert _ _ _

def normalize : List ℕ → List ℕ
  | [] => []
  | r :: rs => if r % 44 = 1 then normalize rs
    else place (r % 44) (normalize rs)

/-- Implementation-independent description of the normalization. -/
theorem normalize_eq (fs : List ℕ) :
    normalize fs = ((fs.map (· % 44)).filter (· != 1)).insertionSort (· ≤ ·) := by
  induction fs with
  | nil => simp [normalize]
  | cons r rs ih =>
    by_cases h : r % 44 = 1 <;> simp [normalize, ih, h, place_eq]

def short27 : List (List ℕ) :=
  [[31], [3,25], [5,15], [3,5,5], [3,15,31], [15,15,15],
    [3,5,15,15], [3,15,15,15,15]]

def short31 : List (List ℕ) :=
  [[3,37], [9,27], [3,3,27], [3,9,9], [3,3,3,9], [3,3,3,3,3]]

def Exceptional (T : ℕ) (rs : List ℕ) : Prop :=
  (T = 27 ∧ rs ∈ short27) ∨
  (T = 31 ∧ (rs ∈ short31 ∨ ∃ n : ℕ, rs = List.replicate (2*n+1) 23))

private def support : List ℕ → List ℕ
  | [] => [1,3,5,15]
  | r :: rs => support rs ++ (support rs).map (fun x => r*x % 44)

private theorem step {x r : ℕ} {rs : List ℕ} :
    x ∈ support (r :: rs) ↔ x ∈ support rs ∨ ∃ y ∈ support rs, r*y % 44 = x := by
  simp only [support, List.mem_append, List.mem_map]

private theorem perm {rs ss : List ℕ} (h : rs.Perm ss) :
    ∀ x, x ∈ support rs ↔ x ∈ support ss := by
  induction h with
  | nil => exact fun _ => Iff.rfl
  | cons x _ ih => simp only [step, ih, implies_true]
  | swap x y l =>
    intro z
    simp only [step]
    constructor
    · rintro (h|⟨a,h|⟨b,h,rfl⟩,rfl⟩)
      · exact h.elim (fun h => .inl (.inl h)) (fun ⟨b,h,e⟩ => .inr ⟨b,.inl h,e⟩)
      · exact .inl (.inr ⟨a,h,rfl⟩)
      · exact .inr ⟨_,.inr ⟨b,h,rfl⟩,by simp only [Nat.mul_mod_mod, mul_left_comm x y]⟩
    · rintro (h|⟨a,h|⟨b,h,rfl⟩,rfl⟩)
      · exact h.elim (fun h => .inl (.inl h)) (fun ⟨b,h,e⟩ => .inr ⟨b,.inl h,e⟩)
      · exact .inl (.inr ⟨a,h,rfl⟩)
      · exact .inr ⟨_,.inr ⟨b,h,rfl⟩,by simp only [Nat.mul_mod_mod, mul_left_comm x y]⟩
  | trans _ _ ih jh => exact fun z => (ih z).trans (jh z)

private theorem normStep {x r : ℕ} {rs : List ℕ} :
    x ∈ support (normalize (r :: rs)) ↔
    x ∈ support (normalize rs) ∨ ∃ y ∈ support (normalize rs), r*y % 44 = x := by
  rw [normalize]
  split
  · rename_i h
    refine ⟨Or.inl, ?_⟩
    rintro (hx|⟨y,hy,rfl⟩)
    · exact hx
    have hl : ∀ l : List ℕ, ∀ a ∈ support l, a < 44 := by
      intro l
      induction l with
      | nil => simp [support]
      | cons r rs ih =>
        intro a ha
        rcases step.mp ha with ha|⟨b,_,rfl⟩
        · exact ih a ha
        · exact Nat.mod_lt _ (by decide)
    rwa [← Nat.mod_mul_mod, h, one_mul, Nat.mod_eq_of_lt (hl _ _ hy)]
  · rw [perm (perm_place _ _), step]
    simp only [Nat.mod_mul_mod]

private theorem prod_norm (fs : List ℕ) : (normalize fs).prod % 44 = fs.prod % 44 := by
  induction fs with
  | nil => rfl
  | cons r rs ih =>
    rw [normalize, List.prod_cons, ← Nat.mul_mod_mod r, ← ih, ← Nat.mod_mul_mod r]
    split
    · rename_i h
      rw [h, one_mul, Nat.mod_mod]
    · rw [(perm_place _ _).prod_eq, List.prod_cons, Nat.mul_mod_mod]

private theorem divisor {fs : List ℕ} (hp : ∀ r ∈ fs, Nat.Prime r) :
    ∀ x, x ∈ support (normalize fs) ↔ ∃ d : ℕ, d ∣ 15 * fs.prod ∧ d % 44 = x := by
  induction fs with
  | nil =>
    intro x
    simp only [normalize, support, List.prod_nil, mul_one]
    constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl|rfl|rfl|rfl)
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨3,by decide,rfl⟩
      · exact ⟨5,by decide,rfl⟩
      · exact ⟨15,by decide,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      have hl : d < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
      exact (show ∀ d : Fin 16, d.val ∣ 15 → d.val % 44 ∈ [1,3,5,15] by decide) ⟨d,hl⟩ hd
  | cons r rs ih =>
    specialize ih (fun a h => hp a (List.mem_cons_of_mem _ h))
    intro x
    rw [normStep, List.prod_cons, mul_left_comm 15 r]
    constructor
    · rintro (h|⟨y,hy,rfl⟩)
      · obtain ⟨d,hd,rfl⟩ := (ih _).mp h
        exact ⟨d,dvd_mul_of_dvd_right hd _,rfl⟩
      · obtain ⟨d,hd,rfl⟩ := (ih _).mp hy
        exact ⟨r*d, Nat.mul_dvd_mul_left r hd, (Nat.mul_mod_mod ..).symm⟩
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
      have h := (ih _).mpr ⟨b,hb,rfl⟩
      rcases (Nat.dvd_prime (hp r (by simp))).mp ha with rfl|rfl
      · rw [one_mul]
        exact .inl h
      · exact .inr ⟨_,h,Nat.mul_mod_mod ..⟩

private def avoid27 : List (List ℕ) :=
  [[],[3],[5],[15],[25],[31],[3,5],[3,15],[3,25],[3,31],[5,5],[5,15],[15,15],
   [15,31],[3,5,5],[3,5,15],[3,15,15],[3,15,31],[5,15,15],[15,15,15],
   [3,5,15,15],[3,15,15,15],[15,15,15,15],[3,15,15,15,15]]

private def avoid31 : List (List ℕ) :=
  [[],[3],[9],[27],[37],[3,3],[3,9],[3,27],[3,37],[9,9],[9,27],[3,3,3],
   [3,3,9],[3,3,27],[3,9,9],[3,3,3,3],[3,3,3,9],[3,3,3,3,3]]

set_option maxHeartbeats 2000000 in
private theorem extend27 :
    ∀ l ∈ avoid27, ∀ r ∈ [3,5,9,15,23,25,27,31,37],
      27 ∉ support (r :: l) → place r l ∈ avoid27 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem extend31 :
    ∀ l ∈ avoid31, ∀ r ∈ [3,5,9,15,23,25,27,31,37],
      31 ∉ support (r :: l) → place r l ∈ avoid31 ∨
        place r l = [23] := by
  decide +kernel

private theorem extendPure :
    ∀ r ∈ [3,5,9,15,23,25,27,31,37], 31 ∉ support [r,23] → r = 23 := by
  decide +kernel

private theorem pureSub (n : ℕ) :
    ∀ x ∈ support [23], x ∈ support (List.replicate (n+1) 23) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro x h
    rw [List.replicate_succ]
    exact step.mpr (.inl (ih x h))

private theorem pureMiss (n : ℕ) : 31 ∉ support (List.replicate n 23) := by
  have h : ∀ x ∈ support (List.replicate n 23), x ∈ support [23] := by
    induction n with
    | zero => exact fun x hx => step.mpr (.inl hx)
    | succ n ih =>
      rw [List.replicate_succ]
      intro x hx
      rcases step.mp hx with hx|⟨y,hy,rfl⟩
      · exact ih _ hx
      · exact (show ∀ y ∈ support [23], 23*y % 44 ∈ support [23] by decide +kernel)
          y (ih _ hy)
  exact fun hx => (show 31 ∉ support [23] by decide) (h 31 hx)

private def State (T : ℕ) (l : List ℕ) : Prop :=
  (T = 27 ∧ l ∈ avoid27) ∨
  (T = 31 ∧ (l ∈ avoid31 ∨ ∃ k : ℕ, l = List.replicate (k+1) 23))

private theorem invariant {T : ℕ} {fs : List ℕ}
    (ht : T = 27 ∨ T = 31) (hg : ∀ r ∈ fs, r % 44 ∈ [1,3,5,9,15,23,25,27,31,37])
    (hm : T ∉ support (normalize fs)) : State T (normalize fs) := by
  induction fs with
  | nil =>
    rcases ht with rfl|rfl
    · exact .inl ⟨rfl,by decide⟩
    · exact .inr ⟨rfl,.inl (by decide)⟩
  | cons r rs ih =>
    specialize ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
      (fun hh => hm (normStep.mpr (.inl hh)))
    rw [normalize] at hm ⊢
    by_cases hne : r % 44 = 1
    · rw [ite_eq_left hne]
      exact ih
    rw [ite_eq_right hne] at hm ⊢
    have hr := (List.mem_cons.mp (hg r (by simp))).resolve_left hne
    have hs : T ∉ support (r%44 :: normalize rs) :=
      fun h => hm ((perm (perm_place _ _) T).mpr h)
    rcases ih with ⟨rfl,h⟩|⟨rfl,h|⟨n,h⟩⟩
    · exact .inl ⟨rfl,extend27 _ h _ hr hs⟩
    · rcases extend31 _ h _ hr hs with he|he
      · exact .inr ⟨rfl,.inl he⟩
      · exact .inr ⟨rfl,.inr ⟨0,he⟩⟩
    · rw [h] at hs ⊢
      have hx : r % 44 = 23 := by
        apply extendPure _ hr
        intro hy
        apply hs
        rcases step.mp hy with hy|⟨z,hz,hz'⟩
        · exact step.mpr (.inl (pureSub n _ hy))
        · exact step.mpr (.inr ⟨z,pureSub n _ hz,hz'⟩)
      rw [hx]
      refine .inr ⟨rfl,.inr ⟨n+1,?_⟩⟩
      simp [List.replicate_succ,place]

private theorem evenProd (n : ℕ) :
    (15 * (List.replicate (2*n) 23).prod) % 44 = 15 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ, List.prod_cons,
      List.prod_cons, ← mul_assoc 23, mul_left_comm, ← Nat.mul_mod_mod, ih]
    rfl

private theorem finish {T : ℕ} {l : List ℕ} (h : State T l)
    (htot : (15 * l.prod) % 44 = (T*T) % 44) : Exceptional T l := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h|⟨n,rfl⟩⟩
  · exact .inl ⟨rfl,(show ∀ l ∈ avoid27, (15*l.prod)%44 = (27*27)%44 →
      l ∈ short27 by decide +kernel) _ h htot⟩
  · exact .inr ⟨rfl,.inl ((show ∀ l ∈ avoid31, (15*l.prod)%44 = (31*31)%44 →
      l ∈ short31 by decide +kernel) _ h htot)⟩
  · refine .inr ⟨rfl,.inr ⟨(n+1)/2,?_⟩⟩
    by_cases he : n+1 = 2*((n+1)/2)
    · rw [he,evenProd] at htot
      contradiction
    · exact congrArg (fun k => List.replicate k 23) (by omega)

private theorem sound {T : ℕ} {rs : List ℕ} (h : Exceptional T rs) : T ∉ support rs := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h|⟨n,rfl⟩⟩
  · exact (show ∀ l ∈ short27, 27 ∉ support l by decide +kernel) _ h
  · exact (show ∀ l ∈ short31, 31 ∉ support l by decide +kernel) _ h
  · exact pureMiss _

/-- Certifying a miss needs no additional restrictions on the primes. -/
theorem missing_of_exceptional {T : ℕ} {fs : List ℕ} (hp : ∀ r ∈ fs, Nat.Prime r)
    (h : Exceptional T (normalize fs)) : ¬ ∃ d : ℕ, d ∣ 15 * fs.prod ∧ d % 44 = T :=
  fun hx => sound h ((divisor hp T).mpr hx)

/-- Factor-list criterion, including arbitrary multiplicities and ignored 1 classes. -/
theorem exact {T : ℕ} {fs : List ℕ} (ht : T = 27 ∨ T = 31)
    (hp : ∀ r ∈ fs, Nat.Prime r)
    (hg : ∀ r ∈ fs, r % 44 ∈ [1,3,5,9,15,23,25,27,31,37])
    (htot : (15 * fs.prod) % 44 = (T * T) % 44) :
    (¬ ∃ d : ℕ, d ∣ 15 * fs.prod ∧ d % 44 = T) ↔ Exceptional T (normalize fs) := by
  rw [← divisor hp]
  refine ⟨fun h => finish (invariant ht hg h) ?_, sound⟩
  rwa [← Nat.mul_mod_mod, prod_norm, Nat.mul_mod_mod]

end ESC.ExceptionLists
