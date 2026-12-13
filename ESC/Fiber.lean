module

public import ESC.Mixing

@[expose] public section

/-! Preserve the target in one CRT coordinate while comparing the
supports in the other. Finite subsets suffice to certify a hit. -/

namespace ESC.Fiber

variable {p t q m a b : ℕ}

/-- The two divisors of m are independent. -/
theorem score_iff [NeZero t] (eq : p*t+1 = 4*q*m) :
    Mixing.score t m ≠ 0 ↔ ∃ u v : ℕ, u ∣ m ∧ v ∣ m ∧ t ∣ u+q*v := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  rw [Mixing.score_iff hm]
  constructor
  · intro h
    obtain ⟨u,v,huv,hs⟩ := (Mixing.target eq).mp h
    exact ⟨u,v,(Nat.dvd_mul_right _ _).trans huv,(Nat.dvd_mul_left _ _).trans huv,hs⟩
  rintro ⟨u,v,hu,⟨w,hw⟩,hs⟩
  refine ⟨u*w,by rw [sq];exact Nat.mul_dvd_mul hu ⟨v,hw.trans (mul_comm ..)⟩,?_⟩
  apply (Nat.dvd_add_left (Nat.dvd_mul_left t p)).mp
  rw [show 4*(u*w)+1+p*t = 4*w*(u+q*v) by
    rw [hw] at eq;linarith only [eq]]
  exact dvd_mul_of_dvd_right hs _

def first (a b m : ℕ) (c : ZMod a) : Finset (ZMod b) :=
  (m.divisors.filter fun u : ℕ => (u : ZMod a) = c).image Nat.cast

def second (a b m q : ℕ) (c : ZMod a) : Finset (ZMod b) :=
  (m.divisors.filter fun v => -(↑(q*v) : ZMod a) = c).image fun v => -(↑(q*v) : ZMod b)

private theorem opposite {n u v : ℕ} :
    (u : ZMod n) = -(v : ZMod n) ↔ n ∣ u+v := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem overlap [NeZero (a*b)] (hab : a.Coprime b) (eq : p*(a*b)+1 = 4*q*m) :
    Mixing.score (a*b) m ≠ 0 ↔
      ∃ c : ZMod a, ∃ x ∈ first a b m c, x ∈ second a b m q c := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  rw [score_iff eq]
  constructor
  · rintro ⟨u,v,hu,hv,hs⟩
    have ha := (Nat.dvd_mul_right _ _).trans hs
    have hb := (Nat.dvd_mul_left _ _).trans hs
    refine ⟨u,u,Finset.mem_image.mpr ⟨u,?_,rfl⟩,Finset.mem_image.mpr ⟨v,?_,(opposite.mpr hb).symm⟩⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hm.ne'⟩,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,hm.ne'⟩,(opposite.mpr ha).symm⟩
  rintro ⟨c,x,hx,hy⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,hb⟩ := Finset.mem_image.mp hy
  obtain ⟨du,eu⟩ := Finset.mem_filter.mp hu
  obtain ⟨dv,ev⟩ := Finset.mem_filter.mp hv
  exact ⟨u,v,(Nat.mem_divisors.mp du).1,(Nat.mem_divisors.mp dv).1,
    hab.mul_dvd_of_dvd_of_dvd (opposite.mp (eu.trans ev.symm)) (opposite.mp hb.symm)⟩

/-- A missing residue constrains each fiber separately. -/
theorem capacity [NeZero a] [NeZero b] (hab : a.Coprime b) (eq : p*(a*b)+1 = 4*q*m)
    (miss : Mixing.score (a*b) m = 0) (c : ZMod a) :
    (first a b m c).card + (second a b m q c).card ≤ b.totient := by
  have hc : (a*b).Coprime (4*q*m) := by rw [←eq]; simp
  have hco := hc.of_dvd_left (Nat.dvd_mul_left b a)
  let U := (Finset.univ : Finset (ZMod b)ˣ).image Units.val
  have hU : U.card = b.totient := by
    unfold U
    rw [Finset.card_image_of_injective _ Units.val_injective,
      Finset.card_univ,ZMod.card_units_eq_totient]
  have hsub : first a b m c ∪ second a b m q c ⊆ U := by
    intro x hx
    have hx' : IsUnit x := by
      rcases Finset.mem_union.mp hx with h|h
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hu).1).1
        exact (ZMod.isUnit_iff_coprime u b).mpr
          (hco.of_dvd_right (hd.trans (Nat.dvd_mul_left _ _))).symm
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
        have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hv).1).1
        exact ((ZMod.isUnit_iff_coprime (q*v) b).mpr
          (hco.of_dvd_right (Nat.mul_dvd_mul (Nat.dvd_mul_left _ _) hd)).symm).neg
    obtain ⟨u,hu⟩ := hx'
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
  have hdis : Disjoint (first a b m c) (second a b m q c) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (overlap hab eq).mpr ⟨c,_,hx,hy⟩ miss
  have h := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdis,hU] at h

/-- Use any lists of divisors as certificates. Only distinct residues
in the second coordinate count. -/
theorem solve [NeZero a] [NeZero b] (hp : p.Prime) (hab : a.Coprime b)
    (eq : p*(a*b)+1 = 4*q*m) (c : ZMod a) (U V : Finset (ZMod b))
    (hu : ∀ x ∈ U, ∃ u : ℕ, u ∣ m ∧ (u : ZMod a) = c ∧ (u : ZMod b) = x)
    (hv : ∀ x ∈ V, ∃ v : ℕ, v ∣ m ∧ -(↑(q*v) : ZMod a) = c ∧ -(↑(q*v) : ZMod b) = x)
    (h : b.totient < U.card + V.card) : Sol p := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4*q*m by omega)
  have hU : U ⊆ first a b m c := by
    intro x hx
    obtain ⟨u,hd,ha,hb⟩ := hu x hx
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,ha⟩,hb⟩
  have hV : V ⊆ second a b m q c := by
    intro x hx
    obtain ⟨v,hd,ha,hb⟩ := hv x hx
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,ha⟩,hb⟩
  apply Mixing.solve hp eq
  intro miss
  exact (not_le.mpr h) ((Nat.add_le_add (Finset.card_le_card hU)
    (Finset.card_le_card hV)).trans (capacity hab eq miss c))

theorem example_1201 : Sol 1201 := by
  apply solve (a:=53) (b:=3) (q:=11) (m:=4340) (by norm_num) (by decide) (by decide)
    5 {1,2} {2}
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨217,by decide,by decide,by decide⟩
    · exact ⟨5,by decide,by decide,by decide⟩
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨14,by decide,by decide,by decide⟩
  · decide

end ESC.Fiber
