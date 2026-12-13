module

public import ESC.Hinge

@[expose] public section

/-! Cover all nonresidue classes by using the inverse complementary
factor of (31p+1)/40. -/
namespace ESC.InverseCenter

variable {p q r : ℕ}

def Window (q : ℕ) : Prop :=
  ∃ x y : ℕ, x*y ∣ 10 ∧ 31 ∣ q*x+y

private theorem classes (hq : q%31=3 ∨ q%31=6 ∨ q%31=13 ∨ q%31=15 ∨
    q%31=21 ∨ q%31=26 ∨ q%31=29 ∨ q%31=30) : Window q := by
  rcases hq with h|h|h|h|h|h|h|h
  · exact ⟨10,1,by decide,by omega⟩
  · exact ⟨5,1,by decide,by omega⟩
  · exact ⟨2,5,by decide,by omega⟩
  · exact ⟨2,1,by decide,by omega⟩
  · exact ⟨1,10,by decide,by omega⟩
  · exact ⟨1,5,by decide,by omega⟩
  · exact ⟨1,2,by decide,by omega⟩
  · exact ⟨1,1,by decide,by omega⟩

private theorem finite :
    ∀ a b : Fin 31, a.val*b.val%31=7 → a.val^15%31=30 →
    (a.val=3 ∨ a.val=6 ∨ a.val=13 ∨ a.val=15 ∨ a.val=21 ∨ a.val=26 ∨
      a.val=29 ∨ a.val=30) ∨
    (b.val=3 ∨ b.val=6 ∨ b.val=13 ∨ b.val=15 ∨ b.val=21 ∨ b.val=26 ∨
      b.val=29 ∨ b.val=30) := by decide

theorem cover (he : p*31+1=40*q*r) (hn : q^15%31=30) :
    Window q ∨ Window r := by
  have h : q*r%31=7 := by
    rw [mul_assoc] at he
    omega
  rw [Nat.mul_mod] at h
  rw [Nat.pow_mod] at hn
  exact (finite ⟨q%31,by omega⟩ ⟨r%31,by omega⟩ h hn).imp classes classes

theorem Window.opposite (he : p*31+1=40*q*r) (h : Window q) :
    Unitary.Opposite p 31 := by
  obtain ⟨x,y,⟨d,hd⟩,hy⟩ := h
  exact ⟨q*x,d*r,y,by linear_combination he + 4*q*r*hd,hy⟩

theorem opposite (he : p*31+1=40*q*r) (hn : q^15%31=30) :
    Unitary.Opposite p 31 := by
  rcases cover he hn with h|h
  · exact h.opposite he
  · exact h.opposite (r:=q) (by rw [he];ring)

theorem solve (hp : p.Prime) (he : p*31+1=40*q*r) (hn : q^15%31=30) :
    Sol p := by
  obtain ⟨_,_,_,_,_,h⟩ := Hinge.source hp (opposite he hn)
  exact h.solve.2

private theorem signs :
    ∀ a b : Fin 31, a.val≠0 → (a.val+b.val)%31=0 →
      a.val^15%31=30 ∨ b.val^15%31=30 := by decide

private theorem remove {T a : ℕ} (h : a ∣ 10*T) (hn : a^15%31=30) :
    ∃ q, q ∣ T ∧ q^15%31=30 := by
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp h
  have hu1 : u^15%31=1 := by
    have := Nat.le_of_dvd (by decide : 0 < 10) hu
    interval_cases u <;> first | decide | contradiction
  rw [← he,mul_pow,Nat.mul_mod,hu1,one_mul,Nat.mod_mod] at hn
  exact ⟨v,hv,hn⟩

/-- For this cofactor the Euler test is necessary as well as sufficient. -/
theorem exact {T : ℕ} (he : p*31+1=40*T) :
    Unitary.Opposite p 31 ↔ ∃ q, q ∣ T ∧ q^15%31=30 := by
  constructor
  · rintro ⟨a,d,b,hf,hs⟩
    have h1 : a%31≠0 := by
      intro hz
      have hd : 31 ∣ p*31+1 := (Nat.dvd_of_mod_eq_zero hz).trans
        ⟨4*d*b,by rw [hf];ring⟩
      omega
    have hh : (a%31+b%31)%31=0 := by rw [← Nat.add_mod];exact Nat.mod_eq_zero_of_dvd hs
    have hn := signs ⟨a%31,by omega⟩ ⟨b%31,by omega⟩ h1 hh
    have h2 : 10*T=d*a*b := by linarith
    rcases hn with h|h
    · exact remove ⟨d*b,by rw [h2];ring⟩ (a:=a) (by rw [Nat.pow_mod];exact h)
    · exact remove ⟨d*a,by rw [h2];ring⟩ (a:=b) (by rw [Nat.pow_mod];exact h)
  · rintro ⟨q,⟨r,hr⟩,hn⟩
    exact opposite (q:=q) (r:=r) (by rw [he,hr,mul_assoc]) hn

end ESC.InverseCenter
