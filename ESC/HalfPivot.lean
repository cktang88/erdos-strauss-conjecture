module

public import ESC.RatioTransfer
public import ESC.Remaining

@[expose] public section

/-! Two opposite inverse residues generate a nontrivial move from 2/p to 4/p. -/
namespace ESC.HalfPivot

variable {p s X D R a m F L A d i b c : ℕ}

/-- A negative and a positive inverse of two sharing the square of the row. -/
def Pair (s X : ℕ) : Prop :=
  ∃ D R : ℕ, D*R ∣ X^2 ∧ s ∣ 2*D+1 ∧ 2*R ≡ 1 [MOD s]

/-- The auxiliary ratio at 2/p is (2LA) : (pa). Its multipliers are 2L and F. -/
def Pivot (s X : ℕ) : Prop :=
  ∃ a m L A F d : ℕ, X=a*m*(L*A) ∧ m*L=F*d ∧
    s ∣ 2*(a^2*m)+1 ∧ 2*L*F ≡ 1 [MOD s]

theorem peel (hx : 0 < X) (h : D ∣ m*X^2) :
    ∃ L A F d : ℕ, X=L*A ∧ D=F*L ∧ m*L=F*d := by
  obtain ⟨L,F,A,hL,hfa,hd,ha⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right D hx)
  have hh : F*L ∣ (A^2*(m*L))*L := by
    rw [← hd,show A^2*(m*L)*L=m*(A*L)^2 by ring,←ha]
    exact h
  obtain ⟨d,hm⟩ := (hfa.pow_right 2).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_right hL hh)
  exact ⟨L,A,F,d,ha.trans (mul_comm ..),hd,hm⟩

theorem pair_iff (hx : 0 < X) : Pair s X ↔ Pivot s X := by
  constructor
  · rintro ⟨D,R,hd,h₁,h₂⟩
    obtain ⟨g,U,a,m,hxg,hdg,hg⟩ := peel (D:=D) (m:=1) hx
      (by rw [one_mul]; exact (dvd_mul_right D R).trans hd)
    rw [one_mul] at hg
    subst g
    rw [show a*(a*m)=a^2*m by ring] at hdg
    have hu := Nat.pos_of_mul_pos_left (show 0 < a*m*U by omega)
    have hr : R ∣ m*U^2 := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos
        ((dvd_mul_right D R).trans hd) (by positivity))
      rwa [show D*(m*U^2)=X^2 by rw [hxg,hdg];ring]
    obtain ⟨L,A,F,d,hU,hR,hL⟩ := peel hu hr
    refine ⟨a,m,L,A,F,d,by rw [hxg,hU],hL,by rwa [←hdg],?_⟩
    rwa [show 2*L*F=2*R by rw [hR];ring]
  · rintro ⟨a,m,L,A,F,d,hx',hl,hs,hi⟩
    refine ⟨a^2*m,L*F,⟨d*A^2,?_⟩,hs,by rwa [←mul_assoc]⟩
    rw [hx']
    linear_combination a^2*m*L*A^2*hl

/-- The intermediate sum and the final sum are obtained from the same row. -/
theorem route (hp : 0 < p) (hs : 0 < s) (row : p+s=4*X) (hit : Pair s X) :
    Numerator.Three 2 p ∧ Sol p := by
  have hx : 0 < X := by omega
  obtain ⟨a,m,L,A,F,d,hx',hl,hd,hi⟩ := (pair_iff hx).mp hit
  have hr : p+s=2*(2*X) := by omega
  have prod : p*(2*X) = (2*L*A)*(p*a)*m := by rw [hx'];ring
  have h : s ∣ 2*L*A+p*a := by
    have h₀ := dvd_mul_of_dvd_right hd (2*L*A)
    rw [show 2*L*A*(2*(a^2*m)+1)=2*L*A+p*a+s*a by
      linear_combination 0*row - a*row - 4*a*hx'] at h₀
    exact (Nat.dvd_add_left (Nat.dvd_mul_right s a)).mp h₀
  refine ⟨⟨2*X,_,_,by omega,RatioTransfer.read hp (by omega) hr prod h⟩,?_⟩
  exact RatioTransfer.solve (β:=4) (E:=2*L) (A:=A) (w:=d) hp hs hr row prod h hi
    (by linear_combination 4*hl)

/-- The direct step in the small and large examples of the change of mark. -/
theorem example_small : Sol 3361 :=
  (route (X:=841) (s:=3) (by decide) (by decide) (by decide)
    ⟨1,29,by decide,by decide,by decide⟩).2

theorem example_large : Sol 322030801 :=
  (route (X:=80507713) (s:=51) (by decide) (by decide) (by decide)
    ⟨127,4433*1651,by decide,by decide,by decide⟩).2

/-- Ordinary divisors with opposite residues already give a Type II solution. -/
theorem ordinary {M : ℕ} (hp : (4*M+1).Prime) (hm : M%3=0)
    (row : 4*M+1+s=4*X) (hd : D ∣ X) (hr : R ∣ X)
    (neg : s ∣ 2*D+1) (pos : 2*R ≡ 1 [MOD s]) : QuickII M := by
  have hx : 0 < X := by omega
  have hD := Nat.pos_of_dvd_of_pos hd hx
  have hR := Nat.pos_of_dvd_of_pos hr hx
  obtain ⟨g,u,v,hg,hc,hu,hv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right D hR)
  have hU := Nat.pos_of_mul_pos_right (show 0 < u*g by omega)
  have hV := Nat.pos_of_mul_pos_right (show 0 < v*g by omega)
  have hd' : g ∣ D := ⟨u,hu.trans (mul_comm ..)⟩
  have hco : s.Coprime (2*g) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_right s (2*g)).trans
      (Nat.mul_dvd_mul_left 2 hd'))).mp ((Nat.gcd_dvd_left ..).trans neg)
  have hsum : s ∣ 2*g*(u+v) := by
    rw [show 2*g*(u+v)=2*D+2*R by rw [hu,hv];ring]
    exact Nat.modEq_zero_iff_dvd.mp
      ((pos.add_left (2*D)).trans (Nat.modEq_zero_iff_dvd.mpr neg))
  obtain ⟨w,hw⟩ := hco.dvd_of_dvd_mul_left hsum
  have hw' := Nat.pos_of_mul_pos_left (show 0 < s*w by omega)
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd ((show u ∣ D from ⟨g,hu⟩).trans hd)
    ((show v ∣ R from ⟨g,hv⟩).trans hr)
  have hy : 0 < 4*v*w*k := by
    have := Nat.pos_of_mul_pos_left (show 0 < u*v*k by omega)
    positivity
  obtain ⟨y,he⟩ := Nat.exists_eq_add_of_le hy
  apply quick_of_linear (u:=v) (a:=w) (s:=y) (v:=u) (d:=k) hp hm hV hw' _ (by omega)
  linear_combination w*row + hw + 4*w*hk + u*he

end ESC.HalfPivot
