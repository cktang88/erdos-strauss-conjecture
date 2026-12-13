module

public import ESC.LongRemainder

@[expose] public section

/-! Two consecutive pairs at the same sum cannot both have integral ratios. -/
namespace ESC.Neighbor

private theorem jump {a b c C : ℕ} (hc : 0 < c) (hc4 : c ≤ 4)
    (hb : 0 < b) (hab : b ≤ a)
    (he : (a+b+c)^2 = 4*(1+c*C)*a*b) :
    4*C ≤ 4+c := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_contra! bad
    have h1 : 0 < C := by omega
    have h2 : 4*b+c < 4*C*b*b := by
      have h := Nat.mul_le_mul_right b (show 5+c ≤ 4*C by omega)
      have h' := Nat.mul_le_mul_left c hb
      nlinarith [Nat.mul_le_mul_left (4*C*b) (show 1 ≤ b by omega)]
    have hh : (b+b+c)^2 < 4*(1+c*C)*b*b := by
      nlinarith only [Nat.mul_lt_mul_of_pos_left h2 hc]
    have ba : b < a := lt_of_le_of_ne hab (by rintro rfl; omega)
    have hsum : a*(a+2*(b+c)) + (b+c)^2 = a*(4*(1+c*C)*b) := by
      linear_combination he
    have ap : 0 < a := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le
      ((Nat.mul_le_mul_left_iff ap).mp
        (show a*(a+2*(b+c)) ≤ a*(4*(1+c*C)*b) by omega))
    have prod : a*d = (b+c)^2 := by
      rw [hd, mul_add a (a+2*(b+c)) d] at hsum
      omega
    have dp := Nat.pos_of_mul_pos_left (show 0 < a*d by rw [prod]; positivity)
    have db : d < b := by
      by_contra! h
      have cross : a*b+b*d ≤ a*d+b*b := by
        obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_le hab
        obtain ⟨f, hf'⟩ := Nat.exists_eq_add_of_le h
        rw [he',hf']
        nlinarith
      have ht := congrArg (fun x => x*b) hd
      nlinarith only [ht, hh, prod, cross]
    apply bad.not_ge
    apply ih b ba dp db.le
    have ht := congrArg (fun x => x*d) hd
    nlinarith only [ht, prod]

private theorem common {H G N p K J : ℕ}
    (hN : N = K+J+1) (hH : H+p*N = 4*K*(J+1)) (hG : G+p*N = 4*(K+1)*J)
    (dH : H ∣ N) : H.gcd G ∣ 4 := by
  let g := H.gcd G
  have gh : g ∣ H := Nat.gcd_dvd_left _ _
  have gg : g ∣ G := Nat.gcd_dvd_right _ _
  have gn : g ∣ N := gh.trans dH
  have h : g ∣ 8*K+4 := by
    apply (Nat.dvd_add_left gg).mp
    rw [show 8*K+4+G = H+4*N by linear_combination hG - hH - 4*hN]
    exact dvd_add gh (dvd_mul_of_dvd_right gn _)
  have q : g ∣ 4*K^2 := by
    apply (Nat.dvd_add_left (dvd_add gh (dvd_mul_of_dvd_right gn p))).mp
    rw [show 4*K^2+(H+p*N) = 4*K*N by linear_combination hH - 4*K*hN]
    exact dvd_mul_of_dvd_right gn _
  apply (Nat.dvd_add_left (dvd_mul_of_dvd_right h (2*K))).mp
  rw [show 4+2*K*(8*K+4) = 4*(4*K^2)+(8*K+4) by ring]
  exact dvd_add (dvd_mul_of_dvd_right q _) h

private theorem conic {H G N p K J n : ℕ}
    (hN : N = K+J+1) (hH : H+p*N = 4*K*(J+1)) (hG : G+p*N = 4*(K+1)*J)
    (hn : p+n=N) : (H+G+4)^2 = 4*H*G+16*n*N := by
  zify at *
  linear_combination
    (H-G+4*K-4*J)*(hH-hG) + 8*(hH+hG) - 16*N*hn - 16*(N+K+J+1)*hN

private theorem small {a b c n k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hc4 : c ≤ 4)
    (eqn : (a+b+c)^2 = 4*(1+c*(n*k))*a*b) : 4*(n*k) ≤ 4+c := by
  rcases le_total b a with h|h
  · exact jump hc hc4 hb h eqn
  · apply jump hc hc4 ha h
    linear_combination eqn
private theorem parity {a b g c k n p N K J : ℕ}
    (hp : p%8=1) (hN : N=K+J+1) (hn : p+n=N) (hc : g*c=4)
    (hs : 4*(n*k) ≤ 4+c) (nk : 0 < n) (kk : 0 < k)
    (eqN : N = g*a*b*k)
    (hH : g*a+p*N=4*K*(J+1)) (hG : g*b+p*N=4*(K+1)*J) : False := by
  have rel : g*a+4*J=g*b+4*K := by linear_combination hH-hG
  have gc : g ≤ 4 := hc ▸ Nat.le_mul_of_pos_right g (show 0 < c by
    by_contra! h; have : c = 0 := by omega
    rw [this,mul_zero] at hc; omega)
  have prod := Nat.le_mul_of_pos_right n kk
  have prod' := Nat.le_mul_of_pos_left k nk
  have mul := Nat.mul_mod a b 4
  have ar : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  have br : b%4=0 ∨ b%4=1 ∨ b%4=2 ∨ b%4=3 := by omega
  interval_cases g <;> norm_num at hc
  · have h : n=1 ∨ (n=2 ∧ k=1) := by
      by_cases h : n=2
      · subst n; omega
      · omega
    simp only [one_mul] at hH hG rel eqN
    rcases h with rfl | ⟨rfl,rfl⟩
    · have hpn : 2 ∣ p*N := dvd_mul_of_dvd_right (show 2 ∣ N by omega) _
      have ha : 2 ∣ a := (Nat.dvd_add_left hpn).mp
        (hH.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) K) (J+1))
      have hb : 2 ∣ b := (Nat.dvd_add_left hpn).mp
        (hG.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) (K+1)) J)
      have : 4 ∣ N := eqN.symm ▸ dvd_mul_of_dvd_left (Nat.mul_dvd_mul ha hb) k
      omega
    · rw [mul_one] at eqN
      rcases ar with ar|ar|ar|ar <;> rcases br with br|br|br|br <;>
        rw [ar,br] at mul <;> omega
  · have h : n=1 ∧ k=1 := by omega
    obtain ⟨rfl,rfl⟩ := h
    rw [mul_one, mul_assoc] at eqN
    rcases ar with ar|ar|ar|ar <;> rcases br with br|br|br|br <;>
      rw [ar,br] at mul <;> omega
  · omega
  · simp only [mul_assoc] at eqN; omega
/-- Compare (K,J+1) to (K+1,J). Even the relaxed condition H ∣ N
without a condition on N/H cannot hold at both positions. -/
theorem separate {H G N p K J : ℕ} (hp : p%8=1) (hlt : p < N)
    (hN : N=K+J+1) (hH : H+p*N=4*K*(J+1)) (hG : G+p*N=4*(K+1)*J)
    (dH : H ∣ N) (dG : G ∣ N) : False := by
  have np : 0 < N := by omega
  have ph := Nat.pos_of_dvd_of_pos dH np
  have pg := Nat.pos_of_dvd_of_pos dG np
  let g := H.gcd G
  obtain ⟨n,hn'⟩ := Nat.exists_eq_add_of_le hlt.le
  have hn := hn'.symm
  have nh : 0 < n := by omega
  obtain ⟨c,hc⟩ := common hN hH hG dH
  change 4 = g*c at hc
  have gp := Nat.pos_of_mul_pos_right (show 0 < g*c by omega)
  have cp := Nat.pos_of_mul_pos_left (show 0 < g*c by omega)
  have cb : c ≤ 4 := by have := Nat.le_mul_of_pos_left c gp; omega
  obtain ⟨a,ha⟩ := show g ∣ H from Nat.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ := show g ∣ G from Nat.gcd_dvd_right _ _
  obtain ⟨k,hk⟩ := Nat.lcm_dvd dH dG
  have kp := Nat.pos_of_mul_pos_left (hk ▸ np : 0 < H.lcm G*k)
  have ap := Nat.pos_of_mul_pos_left (ha ▸ ph : 0 < g*a)
  have bp := Nat.pos_of_mul_pos_left (hb ▸ pg : 0 < g*b)
  have eqN : N = g*a*b*k := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      g*N = (H*G)*k := by rw [hk, ← mul_assoc, Nat.gcd_mul_lcm]
      _ = g*(g*a*b*k) := by rw [ha,hb]; ring
  have eq := conic hN hH hG hn
  rw [ha,hb,eqN] at eq
  have eq' : (a+b+c)^2 = 4*(1+c*(n*k))*a*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g^2 by positivity)
    calc
      _ = (g*a+g*b+4)^2 := by rw [← mul_pow]; congr 1; linear_combination -hc
      _ = _ := eq
      _ = _ := by linear_combination 4*g*a*b*n*k*hc
  rw [ha] at hH
  rw [hb] at hG
  exact parity hp hN hn hc.symm (small ap bp cp cb eq') nh kp eqN hH hG

end ESC.Neighbor
