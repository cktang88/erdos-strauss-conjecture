module

public import ESC.Tensor

@[expose] public section

/-! The full marked tables at coprime factors can be isomorphic separately.
A simultaneous output scaling measures their missing correlation.
No geometric theorem or external hypothesis is needed. -/

namespace ESC.ArithmeticTensor

variable {ι : Type} [Fintype ι]

def hits (t : ℕ) (d : ι → ℕ) : Finset (ι × ι) :=
  Finset.univ.filter fun ij => t ∣ 4 * (d ij.1 * d ij.2) + 1

/-- Squared coefficient norm when the local squared weights are 1+A and 1+B. -/
def energy (a b A B : ℕ) (d : ι → ℕ) : ℕ :=
  ∑ ij : ι × ι,
    (1 + A * if a ∣ 4 * (d ij.1 * d ij.2) + 1 then 1 else 0) *
    (1 + B * if b ∣ 4 * (d ij.1 * d ij.2) + 1 then 1 else 0)

def base (a b A B : ℕ) (d : ι → ℕ) : ℕ :=
  Fintype.card (ι × ι) + A * (hits a d).card + B * (hits b d).card

theorem identity {a b : ℕ} (hab : a.Coprime b) (A B : ℕ) (d : ι → ℕ) :
    energy a b A B d = base a b A B d + A * B * (hits (a*b) d).card := by
  have e (x : ℕ) :
    (1 + A * if a ∣ x then 1 else 0) * (1 + B * if b ∣ x then 1 else 0) =
    1 + A * (if a ∣ x then 1 else 0) + B * (if b ∣ x then 1 else 0) +
      A * B * (if a*b ∣ x then 1 else 0) := by
    have h : a*b ∣ x ↔ a ∣ x ∧ b ∣ x :=
      ⟨fun hd => ⟨(Nat.dvd_mul_right _ _).trans hd,(Nat.dvd_mul_left _ _).trans hd⟩,
        fun hh => hab.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    by_cases ha : a ∣ x <;> by_cases hb : b ∣ x <;> simp [h,ha,hb]; ring
  unfold energy base hits
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- Strict excess is necessary and sufficient for any enumeration covering
the divisors of m. Repetitions need not be ruled out. -/
theorem excess {a b A B m : ℕ} [NeZero (a*b)] (hab : a.Coprime b)
    (hA : 0 < A) (hB : 0 < B) (hm : 0 < m) (d : ι → ℕ)
    (hd : ∀ n, n ∣ m ↔ ∃ i, d i = n) :
    base a b A B d < energy a b A B d ↔ Mixing.score (a*b) m ≠ 0 := by
  rw [identity hab, Mixing.score_iff hm, Nat.lt_add_right_iff_pos]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hij⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left h)
    refine ⟨d i * d j, ?_,(Finset.mem_filter.mp hij).2⟩
    rw [sq]
    exact Nat.mul_dvd_mul ((hd _).mpr ⟨i,rfl⟩) ((hd _).mpr ⟨j,rfl⟩)
  · rintro ⟨D,hD,ht⟩
    rw [sq] at hD
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hD
    obtain ⟨i,rfl⟩ := (hd _).mp hx
    obtain ⟨j,rfl⟩ := (hd _).mp hy
    exact Nat.mul_pos (Nat.mul_pos hA hB) (Finset.card_pos.mpr
      ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩)

def left := Tensor.factors 19 3343
def right := Tensor.factors 461 5519

def swap (i : Fin 4) : Fin 4 :=
  match i with
  | 1 => 2
  | 2 => 1
  | _ => i

theorem rows :
    Nat.Prime 31249 ∧ Nat.Prime 1251721 ∧ Nat.Prime 23 ∧
    31249%840 = 169 ∧ 1251721%840 = 121 ∧
    31249*187+1 = 4*23*63517 ∧ 1251721*187+1 = 4*23*2544259 := by
  norm_num

theorem divisors (n : ℕ) :
    (n ∣ 63517 ↔ ∃ i, left i = n) ∧ (n ∣ 2544259 ↔ ∃ i, right i = n) :=
  ⟨Tensor.four (x:=19) (y:=3343) (by norm_num) (by norm_num) n,
   Tensor.four (x:=461) (y:=5519) (by norm_num) (by norm_num) n⟩

/-- Both labels of the local products are fixed on the output side.
The two input relabelings are deliberately different. -/
theorem marked :
    Function.Involutive swap ∧
    ∀ i j, (left i * left j) % 11 = (right (swap i) * right (swap j)) % 11 ∧
      (left i * left j) % 17 = (right i * right j) % 17 := by
  unfold Function.Involutive
  decide +kernel

/- The unmarked global products have identical equality relations,
so one bijection of their images identifies the two tables globally. -/
set_option maxRecDepth 4000 in
theorem same_outputs : ∀ i j k l,
    ((left i * left j) % 187 = (left k * left l) % 187 ↔
     (right i * right j) % 187 = (right k * right l) % 187) := by
  decide +kernel

theorem counts :
    (hits 11 left).card = 4 ∧ (hits 11 right).card = 4 ∧
    (hits 17 left).card = 3 ∧ (hits 17 right).card = 3 ∧
    (hits 187 left).card = 2 ∧ (hits 187 right).card = 0 := by
  decide +kernel

theorem scores : Mixing.score 187 63517 ≠ 0 ∧ Mixing.score 187 2544259 = 0 := by
  obtain ⟨_,_,_,_,hL,hR⟩ := counts
  have h {m : ℕ} := excess (ι:=Fin 4) (m:=m) (a:=11) (b:=17) (A:=3) (B:=8)
    (by decide) (by decide) (by decide)
  constructor
  · apply (h (show 0 < 63517 by decide) left (fun n => (divisors n).1)).mp
    rw [identity (by decide),show 11*17=187 by decide,hL]
    omega
  · by_contra hne
    have he := (h (show 0 < 2544259 by decide) right (fun n => (divisors n).2)).mpr hne
    rw [identity (by decide),show 11*17=187 by decide,hR] at he
    omega

end ESC.ArithmeticTensor
