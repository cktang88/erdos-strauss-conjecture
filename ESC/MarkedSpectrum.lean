module

public import ESC.RemainderPair

@[expose] public section

/-! At fixed determinant, replacing the coordinatewise quotient mark by
divisibility of the product works for a prime-power modulus. For determinant
10 even an exact geometric mean can give a spurious mark. -/
namespace ESC.MarkedSpectrum

open RemainderPair

theorem extract {l : List ℕ} {q k : ℕ} (hq : q.Prime) (hl : l ≠ [])
    (hd : (q^k)^l.length ∣ l.prod) : ∃ z ∈ l, q^k ∣ z := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases hz : q^k ∣ z
    · exact ⟨z,List.mem_cons_self,hz⟩
    cases l with
    | nil => simp [hz] at hd
    | cons w l =>
      rw [List.prod_cons, List.length_cons, ← pow_mul] at hd
      obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp
        (show u ∣ q^(k*((w::l).length+1)) by rw [← he];exact dvd_mul_right _ _)
      obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp
        (show v ∣ q^(k*((w::l).length+1)) by rw [← he];exact dvd_mul_left _ _)
      rw [← pow_add] at he
      have hh := (Nat.pow_right_injective hq.one_lt) he
      have hj : j < k := lt_of_not_ge fun h => hz ((Nat.pow_dvd_pow q h).trans hu)
      rw [mul_add,mul_one] at hh
      have hv' : (q^k)^(w::l).length ∣ (w::l).prod := by
        rw [← pow_mul]
        exact (Nat.pow_dvd_pow q (show k*(w::l).length ≤ i by omega)).trans hv
      obtain ⟨x,hx,h⟩ := ih (by simp) hv'
      exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

theorem solve {l : List ℕ} {p k : ℕ} (hp : 0 < p) (hl : l ≠ [])
    (hr : ∀ z ∈ l, ∃ a b, gap p a b = 2^k ∧ p/a+p/b+1=z)
    (hd : (4*2^k)^l.length ∣ l.prod) : Sol p := by
  have he : 4*2^k = 2^(2+k) := by rw [pow_add];rfl
  rw [he] at hd
  obtain ⟨z,hz,h⟩ := extract Nat.prime_two hl hd
  obtain ⟨a,b,hc,hz'⟩ := hr z hz
  exact RemainderPair.solve hp ⟨a,b,by rw [hc]; positivity,by rwa [hc,he,hz']⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sieve :
    (List.range 181).all (fun a => (List.range (180/a+1)).all fun d =>
      decide (¬ (40*d*a-3529 ∣ 3529*a+10))) = true := by
  decide +kernel

private theorem ordered {a b : ℕ} (hab : a ≤ b) (hc : gap 3529 a b = 10)
    (hd : 40 ∣ 3529/a+3529/b+1) : False := by
  have ha : 0 < a := by
    by_contra! h
    simp [gap,show a=0 by omega] at hc
  obtain ⟨d,hd⟩ := hd
  have he := Nat.div_le_div_left (a:=3529) hab ha
  have h₁ := Nat.mul_le_mul_right a (show 40*d ≤ 2*(3529/a)+1 by omega)
  have h₂ := Nat.div_mul_le_self 3529 a
  have hn : 0 ≤ 3529/b := Nat.zero_le _
  have h₃ := Nat.mul_le_mul_right a (show 1 ≤ d by omega)
  rw [add_mul, mul_assoc 2, mul_assoc 40] at h₁
  have h₄ : d*a ≤ 180 := by omega
  have hs := List.all_eq_true.mp (List.all_eq_true.mp sieve a
    (List.mem_range.mpr (by omega))) d (List.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr h₄)))
  apply of_decide_eq_true hs
  refine ⟨b,?_⟩
  rw [Nat.sub_mul]
  unfold gap at hc
  have h₅ : a*b=3529%a*b+3529%b*a+10 := by omega
  have h₆ : 40*d*a*b = 3529*(a+b)+10 := by
    linear_combination expand 3529 a b + h₅ - a*b*hd
  rw [h₆, mul_add]
  omega

theorem miss {a b : ℕ} (hc : gap 3529 a b = 10) : ¬ 40 ∣ 3529/a+3529/b+1 := by
  intro hd
  rcases le_total a b with h|h
  · exact ordered h hc hd
  · apply ordered h
    · unfold gap at *
      rwa [mul_comm b a, add_comm]
    · rwa [add_comm (3529/b)]

theorem control :
    Nat.Prime 3529 ∧ Mordell 3529 ∧
    gap 3529 59 843 = 10 ∧ gap 3529 39 371 = 10 ∧
    3529/59+3529/843+1 = 64 ∧ 3529/39+3529/371+1 = 100 ∧
    64*100=(4*10*2)^2 := by
  exact ⟨by norm_num,by unfold Mordell; decide,by decide,by decide,by decide,by decide,by decide⟩

theorem cross :
    gap 3529 59 371 = 0 ∧ gap 3529 39 843 = 10737 ∧
    Nat.Coprime 59 843 ∧ Nat.Coprime 39 371 ∧ QuickII 882 := by
  exact ⟨by decide,by decide,by decide,by decide,
    5,by decide,by decide,25,Or.inl (by unfold Transfer.DualAt; decide)⟩

theorem balanced (n : ℕ) : 64^n * 100^n = (4*10*2)^(2*n) := by
  rw [← mul_pow,pow_mul]
  rfl

end ESC.MarkedSpectrum
