module

public import ESC.Numerator
public import ESC.ReservePrime

@[expose] public section

/-! Swap to the larger of the two denominators prime to p.
One division determines the only possible complementary divisor. -/
namespace ESC.LongRemainder

variable {t p K H : ℕ}

def residue (p t K : ℕ) : ℕ := t - p*K % t

private theorem divides (ht : 0 < t) : t ∣ p*K + residue p t K := by
  have h := Nat.mod_lt (p*K) ht
  exact ⟨p*K/t + 1,by unfold residue; rw [mul_add,mul_one]; have := Nat.mod_add_div (p*K) t; omega⟩

theorem unique (ht : t%4=3) (row : p+t=4*K) (hc : t.Coprime K)
    (limit : 4*K^2 ≤ t*(3*t-1)) (hd : H ∣ K^2) (hm : t ∣ p*K+H) :
    H = residue p t K := by
  have hk : 0 < K := by omega
  have hH := Nat.pos_of_dvd_of_pos hd (by positivity)
  have ho := (hc.pow_right 2).of_dvd_right hd
  obtain ⟨r,hr⟩ := hd
  have hh : t ∣ 4*r+1 := by
    apply ho.dvd_of_dvd_mul_left
    rw [show H*(4*r+1)=p*K+H+t*K by linear_combination 4*hr.symm + K*row.symm]
    exact dvd_add hm (dvd_mul_right ..)
  obtain ⟨m,h⟩ := hh
  have low : 3 ≤ m := by
    by_contra! hsmall
    interval_cases m <;> omega
  have hle : H ≤ t := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 3*t-1 by omega)
    have e : 3*t-1 ≤ 4*r := by have := Nat.mul_le_mul_left t low; omega
    calc
      _ ≤ H*(4*r) := Nat.mul_le_mul_left H e
      _ = 4*K^2 := by rw [hr];ring
      _ ≤ _ := limit
  have he := Nat.ModEq.add_left_cancel' (p*K)
    ((Nat.modEq_zero_iff_dvd.mpr hm).trans
      (Nat.modEq_zero_iff_dvd.mpr (divides (p:=p) (K:=K) (by omega : 0 < t))).symm)
  have hR : 0 < residue p t K := by
    unfold residue; have := Nat.mod_lt (p*K) (by omega : 0 < t);omega
  have hR' : residue p t K ≤ t := Nat.sub_le ..
  have hs := Nat.ModEq.add_right_cancel' 1
    (show H-1+1 ≡ residue p t K-1+1 [MOD t] by
      rw [Nat.sub_add_cancel hH,Nat.sub_add_cancel hR]; exact he)
  unfold Nat.ModEq at hs
  rw [Nat.mod_eq_of_lt (by omega : H-1<t),
    Nat.mod_eq_of_lt (by omega : residue p t K-1<t)] at hs
  omega

/-- Every large row has a single candidate, even before testing its divisibility. -/
theorem test (ht : t%4=3) (row : p+t=4*K) (hc : t.Coprime K)
    (limit : 4*K^2 ≤ t*(3*t-1)) :
    (∃ D, D ∣ K^2 ∧ t ∣ p*K+D) ↔ residue p t K ∣ K^2 := by
  constructor
  · rintro ⟨D,hd,hm⟩
    rwa [← unique ht row hc limit hd hm]
  · exact fun h => ⟨_,h,divides (by omega)⟩

theorem solve (hp : 0 < p) (hp4 : p.Coprime 4) (ht : 0 < t)
    (row : p+t=4*K) (h : residue p t K ∣ K^2) : Sol p := by
  have hm : t ∣ p^2+4*residue p t K := by
    apply (Nat.dvd_add_left (dvd_mul_left t p)).mp
    rw [show p^2+4*residue p t K + p*t = 4*(p*K+residue p t K) by linear_combination p*row]
    exact dvd_mul_of_dvd_right (divides ht) _
  obtain ⟨y,z,hy,hz,he⟩ := Numerator.read hp hp4 (W:=K) ⟨t,_,row,h,hm⟩
  exact ⟨K,y,z,by omega,hy,hz,he⟩

def Target (p : ℕ) : Prop :=
  ∃ t : ℕ, p < t ∧ t%4=3 ∧ residue p t ((p+t)/4) ∣ ((p+t)/4)^2

theorem sol_iff (hp : p.Prime) (hr : ThirdResidual p) (hn : ¬ QuickII (p/4)) :
    Sol p ↔ Target p := by
  have hm := hr.mod_eight
  constructor
  · intro hh
    obtain ⟨u,a,s,hu,ha,_,hsmall,_,_,hlt,⟨b,hb⟩,⟨d,hd⟩⟩ :=
      (sol_iff_short_pair hp hr hn).mp hh
    have hul : u < p := by have := Nat.le_mul_of_pos_right (22*u) ha; omega
    have hd0 := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by omega)
    obtain ⟨t,ht,he⟩ := ReservePrime.swap ha hu hb.symm hd
    have join : s*t=p^2+4*(u^2*d) := by
      linear_combination t*hd + 4*u*d*ht - p*he
    have hl : p < t := by
      by_contra! h
      have := Nat.mul_le_mul hlt.le h
      nlinarith [show 0 < u^2*d by positivity]
    have hc : t.Coprime p := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hpu : p ∣ u := (Nat.dvd_add_right (dvd_mul_left p b)).mp
        (show p ∣ b*p+u by rw [← ht];exact dvd_mul_of_dvd_left h _)
      exact Nat.not_dvd_of_pos_of_lt hu hul hpu
    let X := u*b*d
    have row : p+t = 4*X := by unfold X;rw [add_comm,he];ring
    have cx : t.Coprime X := (Nat.coprime_self_add_right.mpr hc).of_dvd_right
      ⟨4,by rw [add_comm t,row,mul_comm]⟩
    have lim : 4*X^2 ≤ t*(3*t-1) := by
      have h : 2*X ≤ t := by omega
      calc
        _ = 2*X*(2*X) := by ring
        _ ≤ t*(3*t-1) := Nat.mul_le_mul h (by omega)
    refine ⟨t,hl,by omega,?_⟩
    rw [show (p+t)/4=X by omega]
    apply (test (by omega) row cx lim).mp
    refine ⟨u^2*d,⟨b^2*d,by unfold X;ring⟩,⟨a*u*d,?_⟩⟩
    unfold X
    linear_combination u*d*ht.symm
  rintro ⟨t,hl,ht,h⟩
  have hc : p.Coprime 4 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
      show p%4=1 by omega]
    simp
  exact solve hp.pos hc (by omega) (by omega : p+t=4*((p+t)/4)) h

theorem conjecture_iff : Conjecture ↔
    ∀ p, p.Prime → FourthResidual p → ¬ QuickII (p/4) → Sparse p → Target p := by
  rw [conjecture_iff_pointwise]
  unfold Pointwise
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hr =>
    forall_congr' fun hn => forall_congr' fun _ =>
    ((sol_iff_short_pair hp hr.1 hn).symm.trans (sol_iff hp hr.1 hn))

end ESC.LongRemainder
