module

public import ESC.AdelicPair

@[expose] public section

/-! Move a divisor of the quotient sum into the common scale of both
indices. A square gap then absorbs the entire quotient condition. -/
namespace ESC.DyadicSupport

open RemainderPair AdelicPair

variable {p a b c g M : ℕ}

theorem quotient (hg : 0 < g) (h : g ∣ p/a+p/b+1) :
    p/a+p/b+1 = g*(p/(g*a)+p/(g*b)+1) := by
  have u := Nat.mod_add_div (p/a) g
  have v := Nat.mod_add_div (p/b) g
  have l := Nat.mod_lt (p/a) hg
  have r := Nat.mod_lt (p/b) hg
  have e : p/a+p/b+1 = (p/a%g+p/b%g+1) + g*(p/a/g+p/b/g) := by
    rw [mul_add]
    omega
  rw [e] at h
  have ht := (Nat.dvd_add_left (dvd_mul_right g _)).mp h
  have t : p/a%g+p/b%g+1 = g := by
    obtain ⟨n,hn⟩ := ht
    have hn1 : n ≠ 0 := by intro h0; rw [h0,mul_zero] at hn; omega
    have hn2 : n < 2 := by
      by_contra! h2
      have := Nat.mul_le_mul_left g h2
      omega
    rw [show n = 1 by omega,mul_one] at hn
    exact hn
  rw [e,t,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm g a,mul_comm g b]
  ring

theorem dilate (hg : 0 < g) (hc : c+(p%a*b+p%b*a)=a*b)
    (h : g ∣ p/a+p/b+1) :
    g*c+(p%(g*a)*(g*b)+p%(g*b)*(g*a))=(g*a)*(g*b) := by
  have eq : (p/(g*a)+p/(g*b)+1)*((g*a)*(g*b)) = p*(g*a+g*b)+g*c := by
    linear_combination g*(balance hc) - g*a*b*(quotient hg h)
  linear_combination expand p (g*a) (g*b) - eq

theorem descend (hg : 0 < g) (hc : c+(p%a*b+p%b*a)=a*b)
    (h : g*c+(p%(g*a)*(g*b)+p%(g*b)*(g*a))=(g*a)*(g*b))
    (ha : 0 < a) (hb : 0 < b) : g ∣ p/a+p/b+1 := by
  refine ⟨p/(g*a)+p/(g*b)+1, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < g*a*b by positivity)
  linear_combination g*(balance hc) - balance h

theorem scale_iff (hg : 0 < g) (hc : 0 < gap p a b) :
    g ∣ p/a+p/b+1 ↔ gap p (g*a) (g*b) = g*gap p a b := by
  have h0 : gap p a b+(p%a*b+p%b*a)=a*b := by unfold gap at *; omega
  constructor
  · intro h
    have := dilate hg h0 h
    unfold gap
    rw [← this]
    exact Nat.add_sub_cancel _ _
  · intro h
    have ht : 0 < a*b := by omega
    apply descend hg h0 _ (Nat.pos_of_mul_pos_right ht) (Nat.pos_of_mul_pos_left ht)
    have := Nat.mul_pos hg hc
    unfold gap at h
    unfold gap at this ⊢
    omega

theorem extract (hp : 0 < p) (hc : 0 < gap p (g*a) (g*b))
    (hd : 4*gap p (g*a) (g*b) ∣ g^2) : Sol p := by
  let C := gap p (g*a) (g*b)
  have h : C+(p%(g*a)*(g*b)+p%(g*b)*(g*a)) = g*a*(g*b) := by
    unfold C gap at *
    omega
  have hg : 0 < g := by
    by_contra! hz
    simp [show g=0 by omega,gap] at hc
  have hv : g ∣ C := by
    apply (Nat.dvd_add_left (show g ∣ p%(g*a)*(g*b)+p%(g*b)*(g*a) from
      dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _) (dvd_mul_of_dvd_right (dvd_mul_right ..) _))).mp
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨u,hu⟩ := hv
  have hu' : 0 < u := Nat.pos_of_mul_pos_left (show 0 < g*u by rw [← hu];exact hc)
  obtain ⟨k,hk⟩ := hd
  have hg' : g = 4*u*k := by
    apply Nat.eq_of_mul_eq_mul_left hg
    change g^2 = 4*C*k at hk
    rw [hu] at hk
    linear_combination hk
  have ht : 0 < g*a*(g*b) := by rw [← h]; exact Nat.add_pos_left hc _
  have ha := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right ht)
  have hb := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left ht)
  let Z := p/(g*a)+p/(g*b)+1
  let d := k*Z
  have hv' : 4*u*d*a*b = p*(a+b)+u := by
    apply Nat.eq_of_mul_eq_mul_left hg
    have he := balance h
    rw [hu] at he
    unfold d Z
    linear_combination he - g*a*b*(p/(g*a)+p/(g*b)+1)*hg'
  have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*u*d from
    Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (show 0 < 4*u*d*a*b by rw [hv'];omega)))
  refine ⟨d*u*a,d*u*b,p*d*a*b,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  linear_combination p*d^2*u*a*b*hv'

/-- The two halves of a dyadic lift are opposite precisely at the next
doubling of the positive gap. -/
theorem halves (hc : 0 < gap p a b) :
    gap p (2*a) (2*b) = 2*gap p a b ↔
      (p%(2*a) < a ↔ b ≤ p%(2*b)) := by
  have ht : 0 < a*b := by unfold gap at *; omega
  have half (n : ℕ) (hn : 0 < n) : p%(2*n) < n ↔ (p/n)%2=0 := by
    rw [← Nat.div_eq_zero_iff_lt hn, Nat.mod_mul_left_div_self p n 2]
  rw [← scale_iff (by decide) hc, ← not_lt,half _ (Nat.pos_of_mul_pos_right ht),
    half _ (Nat.pos_of_mul_pos_left ht)]
  omega

def SquareGap (p : ℕ) : Prop :=
  ∃ g a b : ℕ, 0 < g ∧ 4*gap p (g*a) (g*b) = g^2

theorem of_match (h : Match p) : SquareGap p := by
  obtain ⟨a,b,hc,hd⟩ := h
  refine ⟨4*gap p a b,a,b,by positivity,?_⟩
  rw [(scale_iff (by positivity) hc).mp hd]
  ring

theorem solve (hp : 0 < p) (h : SquareGap p) : Sol p := by
  obtain ⟨g,a,b,hg,he⟩ := h
  exact extract hp (Nat.pos_of_mul_pos_left
    (show 0 < 4*gap p (g*a) (g*b) by rw [he]; positivity)) (dvd_of_eq he)

theorem conjecture_iff :
    Conjecture ↔ ∀ M : ℕ, (4*M+1).Prime → Mordell (4*M+1) →
      ¬ QuickII M → SquareGap (4*M+1) := by
  refine ⟨fun h M hp hm hn => of_match (RemainderPair.conjecture_iff.mp h M hp hm hn),
    fun h => RemainderPair.conjecture_iff.mpr ?_⟩
  intro M hp hm hn
  have h3 : M%3=0 := by simp [Mordell] at hm; omega
  exact of_tight (by omega)
    (((quick_or_tight hp h3).mp (solve hp.pos (h M hp hm hn))).resolve_left hn)

/-- After choosing the sum, a signed strip of width eight times u is
enough. The lower side can pass through zero in natural arithmetic. -/
theorem strip {u : ℕ} (hu : 0 < u) (hs : 4*u ∣ a+b+u) (hp : p=4*M+1)
    (hl : 4*u*a*b < p%(4*u*a)*b+p%(4*u*b)*a+5*u)
    (hr : p%(4*u*a)*b+p%(4*u*b)*a < 4*u*a*b+3*u) : SquareGap p := by
  let R := p%(4*u*a)*b+p%(4*u*b)*a
  obtain ⟨n,hn⟩ := hs
  have hd : 4*u ∣ R+u := by
    have hh : 4*u ∣ R+u+4*u*((p/(4*u*a)+p/(4*u*b))*a*b) := by
      refine ⟨n+4*M*n-M,?_⟩
      have ht : 1 ≤ n := by
        by_contra! h
        rw [show n=0 by omega,mul_zero] at hn
        omega
      have hM : M ≤ n+4*M*n := by nlinarith
      rw [Nat.mul_sub,← Nat.add_left_inj (n:=4*u*M),Nat.sub_add_cancel
        (Nat.mul_le_mul_left _ hM)]
      unfold R
      linear_combination b*(Nat.mod_add_div p (4*u*a)) +
        a*(Nat.mod_add_div p (4*u*b)) + (a+b)*hp + (4*M+1)*hn
    exact (Nat.dvd_add_left (dvd_mul_right ..)).mp hh
  obtain ⟨k,hk⟩ := hd
  change 4*u*a*b < R+5*u at hl
  change R < 4*u*a*b+3*u at hr
  have eq : k = a*b := by
    rw [mul_assoc (4*u)] at hl hr
    by_contra! h
    rcases lt_or_gt_of_ne h with h|h
    · have := Nat.mul_le_mul_left (4*u) h
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left (4*u) h
      rw [Nat.mul_succ] at this
      omega
  rw [eq] at hk
  have he : (4*u*a)*(4*u*b) = p%(4*u*a)*(4*u*b)+p%(4*u*b)*(4*u*a)+4*u*u := by
    unfold R at hk
    linear_combination -(4*u*hk)
  refine ⟨4*u,a,b,by positivity,?_⟩
  unfold gap
  rw [he,Nat.add_sub_cancel_left]
  ring

end ESC.DyadicSupport
