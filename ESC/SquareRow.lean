module

public import ESC.ResidualMark

@[expose] public section

/-! Both solution types on the same linear rows, after removing
one negative prime from the row and its square from the divisor. -/
namespace ESC.SquareRow

open scoped NumberTheorySymbols
open Exchange Transfer

variable {p M q W s r : ℕ}

structure Base (p q W s r : ℕ) : Prop where
  prime : q.Prime
  negative : J(q | p) = -1
  row : p+s=4*q*W
  factor : r ∣ W^2

def Hit (p : ℕ) : Prop :=
  ∃ q W s r, Base p q W s r ∧
    ((s < p ∧ s ∣ 4*(q^2*r)+p) ∨ s ∣ 4*(q^2*r)+1)

theorem direct (hf : Negative.Fixed p) : Hit p := by
  obtain ⟨s,q,u,v,d,hs,_,h,he⟩ := hf
  refine ⟨q,u*v*d,s,v^2*d,⟨h.prime,h.negative,by rw [he];ring,⟨u^2*d,by ring⟩⟩,
    .inl ⟨hs,?_⟩⟩
  apply (Nat.dvd_add_left (dvd_refl s)).mp
  rw [show 4*(q^2*(v^2*d))+p+s=(u+q*v)*(4*q*v*d) by linear_combination he]
  exact dvd_mul_of_dvd_left h.target _

/-- Reverse the two factors when necessary. The new s need not be short. -/
theorem reflected (hf : Negative.Reciprocal p) : Hit p := by
  obtain ⟨m,q,u,v,d,_,_,_,h,he⟩ := hf
  obtain ⟨k,hk⟩ := h.target
  have hm : 0 < m := Nat.pos_of_mul_pos_right
    (show 0 < m*k by have := h.left;omega)
  have hy : p*m + (4*(q^2*(v^2*d))+1) = (4*q*(v*d*k))*m := by
    linear_combination he + 4*q*v*d*hk
  have hl : p < 4*q*(v*d*k) := by
    by_contra! hh
    have := Nat.mul_le_mul_right m hh
    omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hl.le
  refine ⟨q,v*d*k,s,v^2*d,⟨h.prime,h.negative,hs.symm,⟨d*k^2,by ring⟩⟩,
    .inr ⟨m,?_⟩⟩
  linear_combination hy + m*hs

theorem Base.square (h : Base (4*M+1) q W s r) :
    q^2 ∣ leastTarget M (q^2*r) := by
  have hq : ¬q ∣ M := by
    intro hd
    have he : 4*M+1 ≡ 1 [MOD 4*q] :=
      Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left 4 hd))
    have hn := h.negative
    rw [jacobiSym.mod_right' q (Nat.odd_iff.mpr (by omega)),
      show (4*M+1)%(4*q)=1%(4*q) from he,
      ← jacobiSym.mod_right' q (Nat.odd_iff.mpr (by decide : 1%2=1)),jacobiSym.one_right] at hn
    norm_num at hn
  have hc := (((h.prime.coprime_iff_not_dvd.mpr hq).pow_right 2).pow_left 2)
  apply (hc.of_dvd_right (Nat.gcd_dvd_right (q^2*r) (M^2))).dvd_of_dvd_mul_left
  unfold leastTarget
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  exact Nat.dvd_mul_right ..

theorem Hit.sol (hp : (4*M+1).Prime) (hm : Mordell (4*M+1))
    (h : Hit (4*M+1)) : Sol (4*M+1) := by
  obtain ⟨q,W,s,r,h,hh⟩ := h
  have he := h.row
  have hd : 4 ∣ 4*M+1+s := ⟨q*W,by rw [he];ring⟩
  let j := (s+1)/4
  have hj : 0 < j := by unfold j;omega
  have hs : 4*j-1=s := by unfold j;omega
  have hx : M+j=q*W := by rw [mul_assoc] at he;omega
  have hr : q^2*r ∣ (M+j)^2 := by rw [hx,mul_pow];exact Nat.mul_dvd_mul_left _ h.factor
  have hc : (4*j-1).Coprime 4 :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*j)).mpr
      (Nat.coprime_one_left _)).of_dvd_right (Nat.dvd_mul_right ..)
  rw [← hs] at hh
  rcases hh with ⟨hlt,hb⟩|hb
  · have h3 : M%3=0 := by simp [Mordell] at hm;omega
    apply (quick_or_tight hp h3).mpr
    apply Or.inl
    apply (residual_shortII_iff hp h3).mp
    apply (fixed_iff_shortII hp).mp
    refine ⟨j,q^2*r,hj,by omega,hr,hc.dvd_of_dvd_mul_left ?_⟩
    rw [show 4*(M+j+q^2*r)=4*j-1+(4*(q^2*r)+(4*M+1)) by omega]
    exact dvd_add dvd_rfl hb
  · have hmk : Marked M j (q^2*r) := by
      refine ⟨hr,hc.dvd_of_dvd_mul_left ?_⟩
      rw [show 4*(j+q^2*r)=4*j-1+(4*(q^2*r)+1) by omega]
      exact dvd_add dvd_rfl hb
    obtain ⟨a,d,u,_,_,_,_,hρ,hX⟩ := ResidualMark.factor hj hmk
    obtain ⟨m,v,_,_,hv,hu⟩ := ResidualMark.decode hj hmk hρ hX
    obtain ⟨_,_,_,_,_,hh⟩ := Hinge.source hp (m:=m)
      ⟨v,d,a,hv,⟨u,by rw [add_comm,hu,mul_comm]⟩⟩
    exact hh.solve.2

theorem exact (hp : (4*M+1).Prime) (hm : Mordell (4*M+1)) :
    Sol (4*M+1) ↔ Hit (4*M+1) :=
  ⟨fun h => ((Negative.exact hp hm).mp h).elim direct reflected,Hit.sol hp hm⟩

/-- The common row problem. The existence statement on the right remains open. -/
theorem conjecture_iff :
    Conjecture ↔ ∀ M : ℕ, (4*M+1).Prime → Mordell (4*M+1) → Hit (4*M+1) := by
  rw [conjecture_iff_primes]
  constructor
  · exact fun h M hp hm => (exact hp hm).mp (h _ hp)
  · intro h p hp
    by_cases hm : Mordell p
    · obtain ⟨M,rfl⟩ : ∃ M, p=4*M+1 := ⟨p/4, by simp [Mordell] at hm;omega⟩
      exact (exact hp hm).mpr (h M hp hm)
    exact sol_of_not_mordell hp hm

end ESC.SquareRow
