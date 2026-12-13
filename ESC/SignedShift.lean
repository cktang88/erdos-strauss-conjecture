module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-! A sign relation between j and |p-4j| forces reflection on representatives.
At an odd index x, its inverse under doubling up to sign is (p-x)/2.
The distance of 3x from p then halves. -/

namespace ESC.SignedShift

variable {p : ℕ} {f : ℕ → ℤ}

theorem half (hp : p.Prime) (h3 : p ≠ 3)
    (hm : ∀ x y : ℕ, f (x*y) = f x * f y) (h2 : f 2 = 1)
    (hs : ∀ j : ℕ, 0 < j → 2*j < p → f j = f (Nat.dist p (4*j)))
    (x : ℕ) (hx : 0 < x) (hl : 2*x < p) : f (p-2*x) = f x := by
  by_cases he : x%2=0
  · let j := x/2
    have h := hs j (by unfold j; omega) (by unfold j; omega)
    rw [show Nat.dist p (4*j)=p-2*x by unfold Nat.dist j; omega] at h
    rw [← h, show x=2*j by unfold j; omega, hm, h2, one_mul]
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let j := (p-x)/2
  have hj : 0 < j := by unfold j; omega
  have ht : 2*j < p := by unfold j; omega
  have h := hs j hj ht
  rw [show Nat.dist p (4*j)=p-2*x by unfold Nat.dist j; omega] at h
  have h' := half hp h3 hm h2 hs j hj ht
  rw [show p-2*j=x by unfold j; omega] at h'
  exact h.symm.trans h'.symm
termination_by Nat.dist (3*x) p
decreasing_by
  have hz : p ≠ 3*x := by
    intro h
    exact h3 ((hp.eq_one_or_self_of_dvd 3 ⟨x,h⟩).resolve_left (by decide)).symm
  unfold Nat.dist
  omega

theorem reflection (hp : p.Prime) (h3 : p ≠ 3)
    (hm : ∀ x y : ℕ, f (x*y) = f x * f y) (h2 : f 2 = 1)
    (hs : ∀ j : ℕ, 0 < j → 2*j < p → f j = f (Nat.dist p (4*j))) :
    ∀ x : ℕ, 0 < x → x < p → f (p-x) = f x := by
  intro x hx hl
  by_cases hp2 : p = 2
  · rw [show p-x=x by omega]
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hev (n : ℕ) (hn : 0 < n) (hlt : n < p) (he : n%2=0) :
      f (p-n) = f n := by
    have h := half hp h3 hm h2 hs (n/2) (by omega) (by omega)
    calc
      f (p-n) = f (p-2*(n/2)) := by rw [show 2*(n/2)=n by omega]
      _ = f (n/2) := h
      _ = f (2*(n/2)) := by rw [hm, h2, one_mul]
      _ = f n := by rw [show 2*(n/2)=n by omega]
  by_cases he : x%2=0
  · exact hev x hx hl he
  have h := hev (p-x) (by omega) (by omega) (by omega)
  rw [show p-(p-x)=x by omega] at h
  exact h.symm

end ESC.SignedShift
