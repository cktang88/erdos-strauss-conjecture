module

public import ESC.GWindow

@[expose] public section

/-! A progression version of the five-pair test. The two step indices
refer to the same seed prime, on opposite rows. -/

namespace ESC.GIndex

open GWindow Leaves

variable {p t x y s c a b k q d j i l : ℕ}

/-- The index on the other side of the linked offsets. -/
theorem index (hc : Inverse.Data p l x y c) (ht : t=y+4*l*j)
    (he : t*s = 4*(l*b)*a^2+1) :
    ∃ i, s=x+4*l*i ∧ a^2*b=c+x*j+t*i := by
  obtain ⟨_,hx,_,_,hxy,_⟩ := hc
  have hx' : t*x=4*l*(c+x*j)+1 := by rw [ht];linarith only [hxy]
  have htx : t*x ≡ 1 [MOD 4*l] := by rw [hx'];simp
  have hts : t*s ≡ 1 [MOD 4*l] := by
    rw [he,show 4*(l*b)*a^2=4*l*(b*a^2) by ring];simp
  have hco : (4*l).Coprime t :=
    (show (4*l).Coprime (t*x) by rw [hx'];simp).of_dvd_right (Nat.dvd_mul_right ..)
  have hs := Nat.ModEq.cancel_left_of_coprime hco (htx.trans hts.symm)
  have hle : x ≤ s := by
    by_contra! hlt
    exact hlt.ne (hs.eq_of_lt_of_lt hx (by omega)).symm
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hle).mp hs
  have his : s=x+4*l*i := by omega
  refine ⟨i,his,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*l)
  linarith only [he,hx',congrArg (t * ·) his]

theorem pair_iff (hc : Inverse.Data p l x y c) (ht : t=y+4*l*j)
    (h : p*t+1=4*(l*b)*k*q) (ha : a ∣ k) :
    t ∣ a+k/a*q ↔ ∃ i, a^2*b=c+x*j+t*i := by
  have he : p*t+1=4*(l*b)*a*(k/a*q) := by
    rw [h,←mul_assoc (4*(l*b)*a), mul_assoc (4*(l*b)) a,Nat.mul_div_cancel' ha]
  rw [← Unitary.root_iff he]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨i,_,hi⟩ := index hc ht hs.symm
    exact ⟨i,hi⟩
  rintro ⟨i,hi⟩
  refine ⟨x+4*l*i,?_⟩
  have hx' : t*x=4*l*(c+x*j)+1 := by rw [ht];linarith only [hc.2.2.2.2.1]
  linarith only [hx',congrArg (4*l * ·) hi]

theorem marked (hc : Core p) (hf : ¬ First p) (ht19 : 19 ≤ t)
    (h : Row p t k a q (l*b)) (hl : Inverse.Data p l x y c)
    (ht : t=y+4*l*j) :
    ∃ i, j ≤ i ∧ t+4*a ≤ x+4*l*i ∧ a^2*b=c+x*j+t*i := by
  obtain ⟨s,hgap,_,_,_,_,hst,_⟩ := direct h hc hf ht19
  obtain ⟨i,hi,he⟩ := index (s:=s) (b:=b) (a:=a) hl ht (by linarith only [hst])
  refine ⟨i,?_,by omega,he⟩
  by_contra! hlt
  have := Nat.mul_le_mul_left (4*l) (show i+1 ≤ j by omega)
  rw [mul_add,mul_one] at this
  have hx := hl.2.1
  omega

theorem lower (hc : Core p) (hf : ¬ First p) (ht19 : 19 ≤ t)
    (h : Row p t k a q (l*b)) (hl : Inverse.Data p l x y c) (ht : t=y+4*l*j) :
    c+(x+y)*j+4*l*j^2 ≤ a^2*b := by
  obtain ⟨i,hji,_,he⟩ := marked hc hf ht19 h hl ht
  rw [he, show c+(x+y)*j+4*l*j^2=c+x*j+t*j by rw [ht]; ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hji) _


private abbrev feasible (l t x : ℕ) : Prop :=
  t < x ∧ x < 4*l ∧
    ((8 ∣ t+1 ∧ 16*l ∣ x*t-1) ∨ (12 ∣ t+1 ∧ 36*l ∣ x*t-1))

set_option maxHeartbeats 800000 in
private theorem seeds : ∀ u v : Fin 15,
    let t := 19+4*u.val
    let x := 19+4*v.val
    ¬ feasible 11 t x ∧ (feasible 13 t x → t = 31 ∧ x = 47) ∧
    ¬ feasible 17 t x ∧ ¬ feasible 19 t x := by decide +kernel

/-- With these small marks even the base row needs a strictly positive
index on the linked row. No quadratic character check is needed. -/
theorem positive (hc : Core p) (hf : ¬ First p) (ht19 : 19 ≤ t)
    (h : Row p t k a q (l*b)) (hl : Inverse.Data p l x y c)
    (ht : t=y+4*l*j) (ls : l=11 ∨ l=13 ∨ l=17 ∨ l=19) :
    ∃ i, 0 < i ∧ j ≤ i ∧ t+4*a ≤ x+4*l*i ∧ a^2*b=c+x*j+t*i := by
  obtain ⟨i,hji,hgap,he⟩ := marked hc hf ht19 h hl ht
  refine ⟨i,?_,hji,hgap,he⟩
  by_contra! hz
  have hi : i=0 := by omega
  have hj : j=0 := by omega
  subst i j
  simp only [mul_zero,add_zero] at ht hgap he
  subst y
  obtain ⟨_,hx,_,_,hxt,hxp⟩ := hl
  have hm := hc.mordell
  simp [Mordell] at hm
  have hx4 : 4 ∣ x+p := (Nat.dvd_mul_right _ _).trans hxp
  have hx3 : x%4=3 := by omega
  have ht3 := (h.root hc hf).residue
  have ha := (h.root hc hf).nonunit
  have fe : feasible l t x := by
    refine ⟨by omega,hx,?_⟩
    have h4 := (Nat.mul_dvd_mul_left 4 h.split).trans h.shift
    have hp : x*t-1=4*l*(a^2*b) := by rw [he,hxt];omega
    rw [hp]
    have hfiv := h.five hc hf
    simp at hfiv
    rcases (show a=2 ∨ a=3 ∨ a=6 by omega) with rfl|rfl|rfl
    · exact Or.inl ⟨h4,b,by ring⟩
    · exact Or.inr ⟨h4,b,by ring⟩
    · exact Or.inl ⟨by omega,9*b,by ring⟩
  have hs := seeds ⟨(t-19)/4,by omega⟩ ⟨(x-19)/4,by omega⟩
  dsimp only at hs
  rw [show 19+4*((t-19)/4)=t by omega,show 19+4*((x-19)/4)=x by omega] at hs
  have hl13 : l=13 := by
    rcases ls with rfl|rfl|rfl|rfl
    · exact (hs.1 fe).elim
    · rfl
    · exact (hs.2.2.1 fe).elim
    · exact (hs.2.2.2 fe).elim
  subst l
  obtain ⟨rfl,rfl⟩ := hs.2.1 fe
  have hp := (window h hc hf ht19).2
  apply hc.noII
  exact ⟨10,by decide,by norm_num;omega,2,Or.inl ⟨by decide,by norm_num;omega⟩⟩

end ESC.GIndex
