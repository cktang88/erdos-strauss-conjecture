module

public import ESC.ProjectiveTensor
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! Primitive representatives preserve the binary column. The reciprocal
parameter is bounded even though the projected rows have no cutoff. -/
namespace ESC.AllColumns

open ProjectiveTensor

variable {p t a b d k K : ℕ}

theorem normalize (hK : 0 < K) (hc : t.Coprime K) (ha : a ∣ K) (hb : b ∣ K)
    (hl : a < b) (hs : a ≡ b [MOD t] ∨ t ∣ a+b) :
    ∃ u v g : ℕ, 0 < u ∧ u < v ∧ u.Coprime v ∧ u*v ∣ K ∧
      (u ≡ v [MOD t] ∨ t ∣ u+v) ∧ a*b = u*v*g^2 := by
  have ha' := Nat.pos_of_dvd_of_pos ha hK
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha'
  have hu : g*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hv : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have co : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have ht := hc.of_dvd_right ((Nat.gcd_dvd_left a b).trans ha)
  have hd : u*v ∣ K := co.mul_dvd_of_dvd_of_dvd
    ((show u ∣ a from ⟨g,hu.symm.trans (mul_comm ..)⟩).trans ha)
    ((show v ∣ b from ⟨g,hv.symm.trans (mul_comm ..)⟩).trans hb)
  refine ⟨u,v,g,Nat.pos_of_mul_pos_left (by rw [hu];exact ha' : 0 < g*u),
    Nat.lt_of_mul_lt_mul_left (by rwa [hu,hv] : g*u < g*v),co,hd,?_,?_⟩
  · rcases hs with h|h
    · exact .inl (Nat.ModEq.cancel_left_of_coprime ht (by rwa [hu,hv]))
    · exact .inr (ht.dvd_of_dvd_mul_left (by rwa [mul_add,hu,hv]))
  rw [← hu,← hv]; ring

theorem bound (ha : 0 < a) (hl : a < b) (hd : 0 < d)
    (he : 4*a*b*d=p*t+1) (h : k*t ≤ b+a) : 2*a*d*k < p := by
  have h1 := Nat.mul_le_mul_left (2*a*d) h
  have h2 := Nat.mul_le_mul_left (2*a*d) (show a+1 ≤ b from hl)
  have h3 : 0 < a*d := Nat.mul_pos ha hd
  apply Nat.lt_of_mul_lt_mul_right (a:=t)
  linarith

theorem plus (ha : 0 < a) (hp : 0 < p) (he : 4*a*b*d=p*t+1)
    (h : k*t=b+a) : p < 4*a*d*k ∧ 4*a*d*k*b=p*b+(k+p*a) := by
  have eq : 4*a*d*k*b=p*b+(k+p*a) := by linear_combination k*he + p*h
  exact ⟨Nat.lt_of_mul_lt_mul_right (a:=b) (by rw [eq]; have := Nat.mul_pos hp ha; omega),eq⟩

theorem minus (ha : 0 < a) (ht : 0 < t) (he : 4*a*b*d=p*t+1)
    (h : k*t+a=b) : 4*a*d*k < p ∧ 4*a*d*k*b+p*a=p*b+k := by
  have eq : 4*a*d*k*b+p*a=p*b+k := by linear_combination k*he + p*h
  have hk : k < b := by have := Nat.le_mul_of_pos_right k ht; omega
  refine ⟨?_,eq⟩
  by_contra! hn
  have hne : 4*a*d*k ≠ p := by
    intro hz
    rw [← hz] at he
    have h4 : 4 ∣ 1 := (Nat.dvd_add_right (show 4 ∣ 4*a*d*k*t from
      ⟨a*d*k*t,by ring⟩)).mp (he ▸ (show 4 ∣ 4*a*b*d from ⟨a*b*d,by ring⟩))
    contradiction
  have := Nat.mul_le_mul_right b (show p+1 ≤ 4*a*d*k by omega)
  nlinarith

theorem mixed : Sol 14401 := by
  let x : Fin 3 → ℕ := ![11,1,10]
  let y : Fin 3 → ℕ := ![82,320,369]
  apply force (N:=11) (u:=9840) (by norm_num) (by decide) x y Finset.univ
  · intro i _
    let t : Fin 3 → ℕ := ![31,319,359]
    let K : Fin 3 → ℕ := ![3608,1148480,3690]
    refine ⟨t i,K i,?_,?_,?_,?_⟩
    · unfold SharedLabel.Row
      fin_cases i <;> decide
    all_goals fin_cases i <;> decide
  · decide
  norm_num

end ESC.AllColumns
