module

public import ESC.One
public import ESC.Linear
public import ESC.FirstPair

@[expose] public section

/-! Two split cofactors from one source divisor. The auxiliary indices
in the unit-quotient and Type II tests are equal. -/

namespace ESC.Crossing

/-- A factorization in which the sum of two parameters divides 4k+1.
The common factor q persists at the two different indices X and X*Y. -/
theorem paired {p X Y D k B q : ℕ} (hs : D = X+Y)
    (hp : p+D = 4*k*(X*Y)) (hk : D ∣ 4*k+1)
    (hB : B+1 = 4*k*X) (hq : q ∣ D) (hx : q ∣ X+1) :
    D ∣ p+X*Y ∧ p+D = 4*(X*Y)*k ∧
      p+X = B*Y ∧ B+1 = 4*X*k ∧ q ∣ B := by
  refine ⟨?_,by rw [hp];ring,?_,by rw [hB];ring,?_⟩
  · apply (Nat.dvd_add_iff_right (dvd_refl D)).mpr
    rw [show D+(p+X*Y) = (4*k+1)*(X*Y) by linarith only [hp]]
    exact dvd_mul_of_dvd_left hk _
  · linarith only [hs,hp,congrArg (· * Y) hB]
  · apply (Nat.dvd_add_iff_left hx).mpr
    rw [show B+(X+1) = (4*k+1)*X by linarith only [hB]]
    exact dvd_mul_of_dvd_left (hq.trans hk) _

/-- Conversely, if X+Y and the Type I divisor fit within a single
period, sharing the auxiliary index forces the sum and product. -/
theorem rigid {p X Y V D k B : ℕ} (hd : 0 < D) (hb : D ≤ 4*k)
    (hxy : 0 < X+Y) (hl : X+Y ≤ 4*k)
    (hI : p+D = 4*k*V) (hII : p+X = B*Y) (hB : B+1 = 4*k*X) :
    D = X+Y ∧ V = X*Y := by
  have he : p+(X+Y) = 4*k*(X*Y) := by
    linarith only [hII,congrArg (· * Y) hB]
  rcases lt_trichotomy V (X*Y) with h|h|h
  · have h₁ := Nat.mul_le_mul_left (4*k) (show V+1 ≤ X*Y by omega)
    rw [mul_add,mul_one] at h₁
    omega
  · rw [h] at hI
    exact ⟨by omega,h⟩
  · have h₁ := Nat.mul_le_mul_left (4*k) (show X*Y+1 ≤ V by omega)
    rw [mul_add,mul_one] at h₁
    omega

/-- Starting with q=3 dividing p+2, use the proper multiples 3*21 at 236
and 3*b at 59. Both give hits, with one and the same auxiliary k. -/
theorem progression (N : ℕ) :
    ∃ p k b : ℕ, p.Prime ∧ N < p ∧ p%840 = 289 ∧ 236 < p ∧
      3 ∣ p+2 ∧ 1 < b ∧ 63 ∣ p+236 ∧ p+63 = 4*236*k ∧
      p+59 = 3*b*4 ∧ 3*b+1 = 4*59*k ∧
      One.UnitHit p ∧ QuickII (p/4) := by
  obtain ⟨p,hn,hp,hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N+163249) (by decide : (297360:ℕ) ≠ 0)
      (by decide : Nat.Coprime 163249 297360)
  obtain ⟨n,he⟩ := (Nat.modEq_iff_dvd' (by omega : 163249 ≤ p)).mp hm.symm
  let k := 173+315*n
  let b := 13609+24780*n
  have h₁ : p+63 = 4*k*(59*4) := by unfold k; omega
  have h₂ : 63 ∣ 4*k+1 := ⟨11+20*n,by unfold k; omega⟩
  have h₃ : 3*b+1 = 4*k*59 := by unfold b k; omega
  obtain ⟨hd,hI,hd',hII,_⟩ := paired (q:=3) (by decide : 63 = 59+4)
    h₁ h₂ h₃ (by decide) (by decide)
  refine ⟨p,k,b,hp,by omega,by omega,by omega,by omega,by unfold b;omega,
    hd,hI,hd',hII,?_,?_⟩
  · apply One.Rows.hit (U:=237) (R:=0) (T:=0) hp (by omega)
    exact Or.inl ⟨236,63,by decide,by omega,by decide,hd,⟨k,by omega⟩⟩
  · have heq : 4*(p/4)+1 = p := by omega
    apply Linear.quick_of_divisor (u:=59) (a:=1) (y:=3*b)
      (by rwa [heq]) (by omega) (by decide) (by decide)
    · rw [one_mul,heq]
      exact ⟨4,hd'⟩
    · exact ⟨k,by omega⟩

end ESC.Crossing
