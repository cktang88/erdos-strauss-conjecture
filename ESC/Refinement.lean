module

public import ESC.Statement
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

/-! Unit fraction sums have a presentation by one family of reversible moves. -/
namespace ESC.Refinement

abbrev Bag := Multiset ℕ
def one (n : ℕ) : Bag := {n}
def value (s : Bag) : ℚ := (s.map fun n : ℕ => (1 : ℚ) / n).sum
def valid (s : Bag) : Prop := ∀ n ∈ s, 0 < n

/-- Split 1/(ka) into 1/(k(a+1)) and 1/(ka(a+1)), or run it backwards.
Bags ignore order. The constructors allow finite chains and unchanged context. -/
inductive Path : Bag → Bag → Prop
  | split (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
      Path (one (k*a)) (one (k*(a+1)) + one (k*a*(a+1)))
  | refl (s) : Path s s
  | symm {s t} : Path s t → Path t s
  | trans {s t u} : Path s t → Path t u → Path s u
  | add {s t u v} : Path s t → Path u v → Path (s+u) (t+v)

variable {s t : Bag}

@[simp] theorem value_add (s t : Bag) : value (s+t) = value s + value t := by
  simp [value]

@[simp] theorem value_one (n : ℕ) : value (one n) = 1 / (n : ℚ) := by
  simp [one, value]

@[simp] theorem value_copies (a n : ℕ) : value (a • one n) = a * (1 / (n : ℚ)) := by
  induction a with
  | zero => simp [value]
  | succ a ih => rw [succ_nsmul, value_add, ih, value_one]; push_cast; ring

theorem Path.sound (h : Path s t) : value s = value t := by
  induction h with
  | split k a hk ha =>
    simp only [value_add, value_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | add _ _ ih ij => rw [value_add, value_add, ih, ij]

theorem Path.copies (h : Path s t) (a : ℕ) : Path (a • s) (a • t) := by
  induction a with
  | zero => simpa using Path.refl 0
  | succ a ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

/-- The only nontrivial step is an adjacent split. -/
theorem equalParts (r : ℕ) (hr : 0 < r) (n : ℕ) (hn : 0 < n) :
    Path (one n) (r • one (n*r)) := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r; rw [Nat.zero_add, mul_one, one_nsmul]; exact Path.refl _
    have hpos : 0 < r := by omega
    have p := (Path.split n r hn hpos).copies r
    rw [nsmul_add, show n*r*(r+1)=n*(r+1)*r by ring] at p
    have q := (ih hpos (n*(r+1)) (by positivity)).symm
    rw [succ_nsmul]
    exact ((ih hpos n hn).trans p).trans ((Path.refl _).add q)

private theorem common (L : ℕ) (hL : 0 < L) (s : Bag)
    (hs : ∀ n ∈ s, n ∣ L) : ∃ a : ℕ, Path s (a • one L) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simpa using Path.refl 0⟩
  | cons n s ih =>
    obtain ⟨a,ha⟩ := ih (fun m hm => hs m (Multiset.mem_cons_of_mem hm))
    obtain ⟨b,hb⟩ := hs n (by simp)
    have pos : 0 < n*b := by omega
    have step := equalParts b (Nat.pos_of_mul_pos_left pos) n (Nat.pos_of_mul_pos_right pos)
    rw [← hb] at step
    refine ⟨b+a,?_⟩
    rw [add_nsmul, ← Multiset.singleton_add]
    exact step.add ha

private theorem prodPos (hs : valid s) : 0 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (hs n (by simp)) (ih (fun m hm => hs m (Multiset.mem_cons_of_mem hm)))

theorem complete (hs : valid s) (ht : valid t) : Path s t ↔ value s = value t := by
  refine ⟨Path.sound,fun h => ?_⟩
  let L := s.prod * t.prod
  have hp : 0 < L := Nat.mul_pos (prodPos hs) (prodPos ht)
  obtain ⟨a,ha⟩ := common L hp s (fun n hn =>
    dvd_mul_of_dvd_left (Multiset.dvd_prod hn) _)
  obtain ⟨b,hb⟩ := common L hp t (fun n hn =>
    dvd_mul_of_dvd_right (Multiset.dvd_prod hn) _)
  rw [ha.sound,hb.sound,value_copies,value_copies] at h
  have he : a=b := by
    exact_mod_cast (mul_right_cancel₀ (by positivity : (1 : ℚ) / L ≠ 0) h)
  subst b
  exact ha.trans hb.symm

theorem four {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Path (4 • one n) (one x + one y + one z) ↔ Eqn n x y z := by
  have hs : valid (4 • one n) := by
    simp [valid, one, Multiset.nsmul_singleton, hn]
  have ht : valid (one x + one y + one z) := by
    simp [valid,one,hx,hy,hz]
  rw [complete hs ht,eqn_iff_rat hn hx hy hz,value_copies,value_add,value_add,
    value_one,value_one,value_one]
  norm_num [div_eq_mul_inv]

theorem conjecture_iff : Conjecture ↔
    ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      Path (4 • one n) (one x + one y + one z) := by
  rw [conjecture_iff_nat]
  constructor
  · intro h n hn
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := h n hn
    exact ⟨x,y,z,hx,hy,hz,(four (by omega) hx hy hz).mpr e⟩
  · intro h n hn
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := h n hn
    exact ⟨x,y,z,hx,hy,hz,(four (by omega) hx hy hz).mp e⟩

end ESC.Refinement
