module

public import ESC.FareyPath

@[expose] public section

/-! All ordered Farey lifts at an offset with a unique small complementary divisor. -/
namespace ESC.FareyTransfer

variable {p X R b t u D y z v : ℕ}

/-- Ordered lift, retaining the denominator of the inserted unit fraction. -/
def Lift (p R b t u : ℕ) : Prop :=
  0 < t ∧ t ≤ b ∧ b+t=R*u ∧ ∃ B, p+R=B*b ∧ 4*t ∣ B

theorem product (hX : p+R=4*X) :
    Lift p R b t u ↔ 0 < t ∧ t ≤ b ∧ b+t=R*u ∧ b*t ∣ X := by
  constructor
  · rintro ⟨ht,hb,hu,B,hB,d,hd⟩
    exact ⟨ht,hb,hu,d,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (by rw [← hX,hB,hd]; ring)⟩
  · rintro ⟨ht,hb,hu,d,hd⟩
    exact ⟨ht,hb,hu,4*t*d,by rw [hX,hd];ring,Nat.dvd_mul_right ..⟩

theorem small (hX : p+R=4*X) (hl : Lift p R b t u) :
    ∃ r, r ∣ X^2 ∧ R ∣ X+r ∧ r ≤ X ∧ b*r=X*t := by
  obtain ⟨ht,hb,hu,d,hd⟩ := (product hX).mp hl
  refine ⟨t*t*d, ⟨b*b*d,by rw [hd];ring⟩,⟨u*t*d,?_⟩,?_,by rw [hd];ring⟩
  · rw [hd]
    linear_combination t*d*hu
  · rw [hd]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right t hb)

/-- Scaling the primitive pair by k is possible exactly at square divisors
of its unused factor. This describes all lifts if there is only one small
complementary divisor in the required class. -/
theorem classify (hX : p+R=4*X) (hR : 0 < R) (hd : X=b*t*D)
    (ht : 0 < t) (hb : t ≤ b) (hu : b+t=R*u) (hcop : b.Coprime t)
    (hone : ∀ r, r ∣ X^2 → R ∣ X+r → r ≤ X → r=t*t*D) :
    Lift p R y z v ↔ ∃ k, 0 < k ∧ k^2 ∣ D ∧ y=b*k ∧ z=t*k ∧ v=u*k := by
  have hx : 0 < X := by omega
  have hb0 : 0 < b := by omega
  constructor
  · intro hl
    obtain ⟨r,hr,hr',hr'',he⟩ := small hX hl
    obtain ⟨hz,hy,hv,hdiv⟩ := (product hX).mp hl
    have hrel : y*t=b*z := by
      apply Nat.eq_of_mul_eq_mul_left hx
      rw [hone r hr hr' hr''] at he
      rw [hd] at he ⊢
      linear_combination b*he
    obtain ⟨k,hk⟩ := hcop.dvd_of_dvd_mul_right (show b ∣ y*t from ⟨z,hrel⟩)
    have hk0 := Nat.pos_of_mul_pos_left (show 0 < b*k by omega)
    have hz' : z=t*k := by
      apply Nat.eq_of_mul_eq_mul_left hb0
      rw [← hrel,hk];ring
    refine ⟨k,hk0,?_,hk,hz',Nat.eq_of_mul_eq_mul_left hR ?_⟩
    · apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hb0 ht)
      rw [← hd,show b*t*k^2=y*z by rw [hk,hz'];ring]
      exact hdiv
    · rw [← hv,hk,hz',← mul_assoc,← hu];ring
  · rintro ⟨k,hk,⟨d,hd'⟩,rfl,rfl,rfl⟩
    exact (product hX).mpr ⟨Nat.mul_pos ht hk,Nat.mul_le_mul_right k hb,
      by rw [← mul_assoc,← hu];ring,d,by rw [hd,hd'];ring⟩

end ESC.FareyTransfer
