module

public import ESC.Linear

@[expose] public section

/-! No QuickII restricts two neighboring linear forms at the same time.
The one surviving exceptional class per form gives Type I directly. -/
namespace ESC.GapStrategy

def Split (q : ℕ) : Prop := q%20=1 ∨ q%20=3 ∨ q%20=7 ∨ q%20=9

variable {M p A B a u q r : ℕ}

theorem restrict_pair (hp : (4*M+1).Prime) (hm : M%3=0) (hn : ¬QuickII M)
    (ha : 0<a) (hu : 0<u) (h : a*u=5)
    (he : a*(4*M+1)+u = 6*(q*r)) :
    q%20 ≠ 19 ∧ q%20 ≠ 13 := by
  have forbid (s : ℕ) (hd : s ∣ 6*(q*r)) : ¬ 20 ∣ s+1 := by
    intro hh
    apply hn
    apply Linear.quick_of_divisor hp hm hu ha (he.symm ▸ hd : s ∣ a*(4*M+1)+u)
    rwa [mul_assoc, mul_comm u a,h]
  have h₁ := forbid q ⟨6*r,by ring⟩
  have h₂ := forbid (3*q) ⟨2*r,by ring⟩
  omega

theorem classify (hp : (4*M+1).Prime) (hm : M%3=0) (hn : ¬QuickII M)
    (ha : 0<a) (hu : 0<u) (h : a*u=5)
    (he : a*(4*M+1)+u = 6*(q*r))
    (hx : (q*r)%20 = 9 ∨ (q*r)%20 = 1)
    (hs : ¬Split q) :
    q%20 = r%20 ∧
      (((q*r)%20=9 ∧ q%20=17) ∨ ((q*r)%20=1 ∧ q%20=11)) := by
  have hl := restrict_pair hp hm hn ha hu h he
  have hr := restrict_pair (q:=r) (r:=q) hp hm hn ha hu h
    (by rw [he,mul_comm q r])
  have table : ∀ x y : Fin 20, x.val≠19 → x.val≠13 → y.val≠19 → y.val≠13 →
      ¬Split x.val → ((x.val*y.val)%20=9 ∨ (x.val*y.val)%20=1) →
      x.val=y.val ∧ (((x.val*y.val)%20=9 ∧ x.val=17) ∨
                   ((x.val*y.val)%20=1 ∧ x.val=11)) := by
    unfold Split
    decide +kernel
  rw [Nat.mul_mod] at hx ⊢
  refine table ⟨q%20,by omega⟩ ⟨r%20,by omega⟩ hl.1 hl.2 hr.1 hr.2 ?_ hx
  simpa [Split] using hs

/-- Every remaining exceptional class forces a Type I witness. -/
theorem force (hp : (4*M+1).Prime) (hm : M%3=0) (hn : ¬QuickII M)
    (hc : (4*M+1)%40=9) (ha : 0<a) (hu : 0<u) (h : a*u=5)
    (he : a*(4*M+1)+u = 6*(q*r))
    (hx : (q*r)%20 = 9 ∨ (q*r)%20 = 1)
    (hs : ¬Split q) : Sol (4*M+1) := by
  obtain ⟨-,he'⟩ := classify hp hm hn ha hu h he hx hs
  have h₀ : 4*u*a = 20 := by rw [mul_assoc,mul_comm u a,h]; rfl
  rcases he' with h₁|h₂
  · apply sol_of_sieve_divisor hp.pos hu ha (dvd_refl _) (s:=3*q)
    · exact ⟨2*r,by rw [he];ring⟩
    rw [h₀]
    omega
  · apply sol_of_sieve_divisor hp.pos hu ha (dvd_refl _) (s:=q)
    · exact ⟨6*r,by rw [he];ring⟩
    rw [h₀]
    omega

/-- A factor seven forces complete splitting using only the Type II exclusion. -/
theorem seven (hp : (4*M+1).Prime) (hm : M%3=0) (hn : ¬QuickII M)
    (ha : 0<a) (hu : 0<u) (h : a*u=5)
    (he : a*(4*M+1)+u = 6*(q*r))
    (hx : (q*r)%20 = 9 ∨ (q*r)%20 = 1)
    (hs : 7 ∣ q*r) : Split q := by
  by_contra hq
  have bad := classify hp hm hn ha hu h he hx hq
  have pull (x y : ℕ) (hh : q*r = x*y) (hc : x%20=q%20) : ¬7∣x := by
    rintro ⟨z,rfl⟩
    have h' : q*r=z*(7*y) := by rw [hh];ring
    have hh' := classify (q:=z) (r:=7*y) hp hm hn ha hu h
      (by rw [← h',he]) (by rwa [← h'])
    have hz : ¬ Split z := by unfold Split;omega
    have := hh' hz
    rw [← h'] at this
    omega
  exact ((show Nat.Prime 7 by decide).dvd_mul.mp hs).elim
    (pull q r rfl rfl) (pull r q (mul_comm ..) bad.1.symm)

theorem coupled (hp : (4*M+1).Prime) (hn : ¬QuickII M)
    (hc : (4*M+1)%840=289 ∨ (4*M+1)%840=529)
    (hA : (4*M+1)+5=6*A) (hB : 5*(4*M+1)+1=6*B) :
    ((∀ q, q ∣ A → Split q) ∨ (∀ q, q ∣ B → Split q)) ∧
    (¬Sol (4*M+1) → ∀ q, q ∣ A ∨ q ∣ B → Split q) := by
  have hm : M%3=0 := by omega
  have hx : (4*M+1)%40=9 := by omega
  constructor
  · rcases hc with hc|hc
    · left
      rintro q ⟨r,hr⟩
      exact seven hp hm hn (a:=1) (u:=5) (r:=r) (by decide) (by decide)
        rfl (by omega) (.inl (by omega)) (by omega)
    · right
      rintro q ⟨r,hr⟩
      exact seven hp hm hn (a:=5) (u:=1) (r:=r) (by decide) (by decide)
        rfl (by omega) (.inr (by omega)) (by omega)
  · rintro hs q (⟨r,hr⟩|⟨r,hr⟩) <;> by_contra hq <;> apply hs
    · exact force hp hm hn hx (a:=1) (u:=5) (r:=r) (by decide) (by decide)
        rfl (by omega) (.inl (by omega)) hq
    · exact force hp hm hn hx (a:=5) (u:=1) (r:=r) (by decide) (by decide)
        rfl (by omega) (.inr (by omega)) hq

end ESC.GapStrategy
