module

public import ESC.Remaining

@[expose] public section

/-! Use one list of Euclidean divisions twice. A positive gap between
two remainders fixes the entire additional divisor in the Type I test. -/
namespace ESC.RemainderPair

variable {p a b c M : ℕ}

def gap (p a b : ℕ) := a*b - (p%a*b + p%b*a)

def Match (p : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < gap p a b ∧ 4*gap p a b ∣ p/a + p/b + 1

theorem expand (p a b : ℕ) :
    (p/a+p/b)*a*b + (p%a*b+p%b*a) = p*(a+b) := by
  linear_combination b * (Nat.mod_add_div p a) + a * (Nat.mod_add_div p b)

theorem solve (hp : 0 < p) (h : Match p) : Sol p := by
  obtain ⟨a,b,hc,d,hd⟩ := h
  have h1 : 0 < a*b := by unfold gap at hc; omega
  have ha := Nat.pos_of_mul_pos_right h1
  have hb := Nat.pos_of_mul_pos_left h1
  have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*gap p a b*d by rw [← hd];exact Nat.succ_pos _)
  have h2 : a*b = p%a*b+p%b*a+gap p a b := by unfold gap at *; omega
  have hv : 4*gap p a b*d*a*b = p*(a+b)+gap p a b := by
    linear_combination expand p a b + h2 - a*b*hd
  refine ⟨d*gap p a b*a,d*gap p a b*b,p*d*a*b,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  linear_combination p*d^2*gap p a b*a*b*hv

theorem of_tight (ho : p%4=1) (h : TightI p) : Match p := by
  obtain ⟨c,a,s,b,d,e,hc,ha,hs,hd,_,hv,he,hsum,he',_⟩ := h
  have hb := Nat.pos_of_mul_pos_left (show 0 < s*b by omega)
  rw [mul_assoc 4 (a^2) d] at he'
  have h3 : 3 ≤ e := by
    have h1 : e ≠ 1 := by
      intro h1
      rw [h1,mul_one] at he'
      have : 4 ∣ s+p := ⟨c*a*d,by rw [he]; ring⟩
      omega
    have h0 : 0 < e := Nat.pos_of_mul_pos_left (show 0 < c*e by omega)
    have h2 : e ≠ 2 := by intro h2; rw [h2] at he'; omega
    omega
  have hc' : c < a+b := by have := Nat.mul_le_mul_left c h3; omega
  have hv' : 4*c*d*a*b = p*(a+b)+c := by linear_combination hv - b*he
  let T := p%a*b+p%b*a+c
  have hlt : T < 2*(a*b) := by
    have h₁ := Nat.mul_le_mul_right b (Nat.mod_lt p ha)
    have h₂ := Nat.mul_le_mul_right a (Nat.mod_lt p hb)
    unfold T
    nlinarith
  have hpos : 0 < T := by unfold T; omega
  have heq : (4*c*d)*(a*b) = (p/a+p/b)*(a*b)+T := by
    unfold T
    linear_combination hv' - expand p a b
  have h₃ : p/a+p/b < 4*c*d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a*b)
    omega
  have h₄ : 4*c*d < p/a+p/b+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a*b)
    rw [add_mul]
    omega
  have hx : 4*c*d=p/a+p/b+1 := by omega
  rw [hx,add_mul,one_mul] at heq
  have hg : gap p a b = c := by unfold gap; unfold T at heq; omega
  exact ⟨a,b,by rwa [hg],by rw [hg];exact ⟨d,hx.symm⟩⟩

theorem conjecture_iff :
    Conjecture ↔ ∀ M : ℕ, (4*M+1).Prime → Mordell (4*M+1) →
      ¬ QuickII M → Match (4*M+1) := by
  rw [conjecture_iff_primes]
  constructor
  · intro h M hp hm hn
    have h3 : M%3=0 := by simp [Mordell] at hm; omega
    exact of_tight (by omega) (((quick_or_tight hp h3).mp (h _ hp)).resolve_left hn)
  · intro h p hp
    by_cases hm : Mordell p
    · obtain ⟨M,rfl⟩ : ∃ M, p=4*M+1 := ⟨p/4, by simp [Mordell] at hm;omega⟩
      have h3 : M%3=0 := by simp [Mordell] at hm; omega
      by_cases hi : QuickII M
      · exact (quick_or_tight hp h3).mpr (.inl hi)
      exact solve hp.pos (h M hp hm hi)
    exact sol_of_not_mordell hp hm

end ESC.RemainderPair
