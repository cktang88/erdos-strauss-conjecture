module

public import ESC.Mixing

@[expose] public section

/-! The target output of the divisor-product tensor matters.
See research/Tensor.md for the scope of the spectral comparison. -/

namespace ESC.Tensor

def factors (x y : ℕ) (i : Fin 4) : ℕ :=
  match i with
  | 0 => 1
  | 1 => x
  | 2 => y
  | 3 => x*y

def left : Fin 4 → ℕ := factors 19 37783
def right : Fin 4 → ℕ := factors 49331 17

theorem rows :
    Nat.Prime 4169929 ∧ Nat.Prime 4871329 ∧ Nat.Prime 167 ∧
    4169929%840 = 169 ∧ 4871329%840 = 169 ∧
    4169929*115+1 = 4*167*717877 ∧ 4871329*115+1 = 4*167*838627 := by
  norm_num

private theorem four {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (d : ℕ) :
    d ∣ x*y ↔ ∃ i : Fin 4, factors x y i = d := by
  rw [Nat.dvd_mul]
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    rcases (Nat.dvd_prime hx).mp hu with rfl|rfl <;>
      rcases (Nat.dvd_prime hy).mp hv with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨2,(one_mul _).symm⟩
    · exact ⟨1,(mul_one _).symm⟩
    · exact ⟨3,rfl⟩
  rintro ⟨i,rfl⟩
  fin_cases i
  · exact ⟨1,1,one_dvd _,one_dvd _,rfl⟩
  · exact ⟨x,1,dvd_refl _,one_dvd _,mul_one _⟩
  · exact ⟨1,y,one_dvd _,dvd_refl _,one_mul _⟩
  · exact ⟨x,y,dvd_refl _,dvd_refl _,rfl⟩

theorem left_divisors (d : ℕ) : d ∣ 717877 ↔ ∃ i, left i = d :=
  four (x:=19) (y:=37783) (by norm_num) (by norm_num) d

theorem right_divisors (d : ℕ) : d ∣ 838627 ↔ ∃ i, right i = d :=
  four (x:=49331) (y:=17) (by norm_num) (by norm_num) d

def relabel (x : Fin 115) : Fin 115 :=
  if x.val^11 % 23 = 22 then ⟨24*x.val % 115, Nat.mod_lt _ (by decide)⟩ else x

set_option maxRecDepth 4000 in
theorem involutive : Function.Involutive relabel := by
  unfold Function.Involutive
  decide +kernel

theorem moves_target : relabel 52 = 52 ∧ relabel 47 = 47 ∧ relabel 86 = 109 ∧
    115 ∣ 4*86+1 ∧ ¬ 115 ∣ 4*109+1 := by decide

def output (d : Fin 4 → ℕ) (i j : Fin 4) : Fin 115 :=
  ⟨d i*d j % 115, Nat.mod_lt _ (by decide)⟩

def incidence (d : Fin 4 → ℕ) (i j : Fin 4) (z : Fin 115) : ℕ :=
  if output d i j = z then 1 else 0

/-- Equality of every tensor entry after one output permutation. -/
theorem same_tensor (i j : Fin 4) (z : Fin 115) :
    incidence left i j z = incidence right i j (relabel z) := by
  have h : ∀ u v, relabel (output left u v) = output right u v := by decide +kernel
  simp only [incidence, ← h, involutive.injective.eq_iff]

/-- Even the two counts of ordered pairs at the individual prime factors
of 115 agree. The pairs counted in the two coordinates need not coincide. -/
def count (d : Fin 4 → ℕ) (t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij =>
    t ∣ 4*(d ij.1*d ij.2)+1).card

theorem counts : count left 5 = 4 ∧ count left 23 = 4 ∧ count left 115 = 2 ∧
    count right 5 = 4 ∧ count right 23 = 4 ∧ count right 115 = 0 := by
  decide +kernel

theorem scores : Mixing.score 115 717877 ≠ 0 ∧ Mixing.score 115 838627 = 0 := by
  constructor
  · exact (Mixing.score_iff (by decide : 0 < 717877)).mpr ⟨27123546691,by decide,by decide⟩
  by_contra h
  obtain ⟨D,hd,ht⟩ := (Mixing.score_iff (by decide : 0 < 838627)).mp h
  rw [sq] at hd
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,rfl⟩ := (right_divisors _).mp hu
  obtain ⟨j,rfl⟩ := (right_divisors _).mp hv
  exact (show ∀ i j, ¬ 115 ∣ 4*(right i*right j)+1 by decide) i j ht

end ESC.Tensor
