module

public import ESC.Linear
public import ESC.Inverse
public import Mathlib.NumberTheory.SumTwoSquares

@[expose] public section

/-! A missed Type II search forces three prescribed norms in SL(2,ℤ). -/
namespace ESC.GaussianPaths

def Squares (n : ℕ) := ∃ x y : ℕ, n = x^2 + y^2

def Frame (n : ℕ) := ∃ a b c d : ℤ,
  a*d-b*c=1 ∧ a^2+b^2+c^2+d^2=n+2

private theorem parity (x : ℤ) : x^2%4=x%2 := by
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rw [pow_two,Int.mul_emod]
  rcases h with h|h|h|h <;> rw [h] <;> omega

private theorem make {n : ℕ} {x y u v : ℤ}
    (h : x^2+y^2=n) (j : u^2+v^2=(n : ℤ)+4)
    (hx : x%2=u%2) (hy : y%2=v%2) : Frame n := by
  let a := (u+x)/2
  let b := (v+y)/2
  let c := (y-v)/2
  let d := (u-x)/2
  have h₁ : u=a+d := by unfold a d; omega
  have h₂ : x=a-d := by unfold a d; omega
  have h₃ : v=b-c := by unfold b c; omega
  have h₄ : y=b+c := by unfold b c; omega
  rw [h₁, h₃] at j
  rw [h₂, h₄] at h
  refine ⟨a,b,c,d,?_,?_⟩ <;> nlinarith only [h,j]

theorem frame_iff {n : ℕ} : Frame n ↔ Squares n ∧ Squares (n+4) := by
  constructor
  · rintro ⟨a,b,c,d,h,j⟩
    refine ⟨⟨(a-d).natAbs,(b+c).natAbs,?_⟩,⟨(a+d).natAbs,(b-c).natAbs,?_⟩⟩ <;>
      zify <;> simp only [sq_abs] <;> nlinarith only [h,j]
  rintro ⟨⟨x,y,h⟩,⟨u,v,j⟩⟩
  zify at h j
  have px := parity x
  have py := parity y
  have pu := parity u
  have pv := parity v
  by_cases hx : (x : ℤ)%2=(u : ℤ)%2
  · exact make h.symm j.symm hx (by omega)
  · rw [add_comm ((u : ℤ)^2)] at j
    exact make h.symm j.symm (by omega) (by omega)

private theorem byFactors (n : ℕ) (good : ∀ q : ℕ, q ∣ n → q%4 ≠ 3) : Squares n := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h3
  exact (good q (Nat.dvd_of_mem_primeFactors hq) h3).elim

private theorem shifted {M : ℕ} (hp : (4*M+1).Prime) (hm : M%3=0)
    (hn : ¬ QuickII M) :
    Squares (4*M+1+4) ∧ Squares (4*M+1+1) ∧ Squares (4*(4*M+1)+1) := by
  refine ⟨byFactors _ ?_,byFactors _ ?_,byFactors _ ?_⟩
  · intro q hq hh
    obtain ⟨j,hj⟩ := hq
    let i := (q+1)/4
    have hi : q+1=4*i := by unfold i; omega
    apply hn
    apply Linear.quick_of_divisor (y:=q) hp hm (by decide : 0 < 1) (by omega : 0 < i)
    · apply (Nat.dvd_add_left (dvd_refl q)).mp
      exact ⟨i*j, by linear_combination i*hj+hi⟩
    · simp [hi]
  · intro q hq hh
    apply hn
    exact Linear.quick_of_divisor (y:=q) hp hm (by decide : 0 < 1) (by decide : 0 < 1)
      (by simpa using hq) (by omega)
  · intro q hq hh
    let i := (q+1)/4
    have hi : q+1=4*i := by unfold i; omega
    have hc : q.Coprime 4 := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hh]
      decide
    apply hn
    apply Linear.quick_of_divisor (y:=q) hp hm (by omega : 0 < i) (by decide : 0 < 1)
    · apply hc.dvd_of_dvd_mul_left
      rw [show 4*(1*(4*M+1)+i)=4*(4*M+1)+1+q by omega]
      exact dvd_add hq (dvd_refl q)
    · simp [hi]

theorem forced {p : ℕ} (hp : p.Prime) (hr : Mordell p) (hn : ¬ QuickII (p/4)) :
    Frame p ∧ Frame (4*p) ∧ Frame (16*p) := by
  simp [Mordell] at hr
  have h : 4*(p/4)+1=p := by omega
  obtain ⟨ha,hb,hc⟩ := shifted (M:=p/4) (by rwa [h]) (by omega) hn
  rw [h] at ha hb hc
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,he⟩ := Nat.Prime.sq_add_sq (show p%4≠3 by omega)
  have times (m : ℕ) (hm : Squares m) : Squares (4*m) := by
    obtain ⟨a,b,hb⟩ := hm
    exact ⟨2*a,2*b,by rw [hb]; ring⟩
  have sp : Squares p := ⟨x,y,he.symm⟩
  refine ⟨frame_iff.mpr ⟨sp,ha⟩,frame_iff.mpr ⟨times p sp,?_⟩,frame_iff.mpr ⟨?_,?_⟩⟩
  · rw [show 4*p+4=4*(p+1) by omega]; exact times _ hb
  · rw [show 16*p=4*(4*p) by omega]; exact times _ (times p sp)
  · rw [show 16*p+4=4*(4*p+1) by omega]; exact times _ hc

end ESC.GaussianPaths
