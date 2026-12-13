module

public import ESC.SquareRow
import Mathlib.Tactic.NormNum.LegendreSymbol

@[expose] public section

/-! Cost of retaining a large divisor of p+4q as part of a new label.
The divisor restriction allows every multiplier, including nonsquares. -/
namespace ESC.CarryPrime

variable {p q L a c h b W r : ℕ}

/-- Transport divisibility from W² to a much smaller difference.
Here W+1=hL, 4qr+1=bL and b>h. -/
theorem transport (hL : 0<L) (hh : 0<h)
    (hb : h<b) (hw : W+1=h*L) (hm : 4*q*r+1=b*L) (hd : r∣W^2) :
    ∃ C : ℕ, 0<C ∧ C*r=(b-h)^2 ∧ b∣C+4*q*h^2 ∧ C*L<4*q*b := by
  obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le hb.le
  have hd0 : 0<d := by omega
  have ht : r∣d^2 := by
    have eq : b*W+d=h*(4*q*r) := by linear_combination b*hw - h*hm - he
    have hx : r∣b*W+d := ⟨h*(4*q), by rw [eq];ring⟩
    have hy : r∣(b*W)^2 := by rw [mul_pow]; exact dvd_mul_of_dvd_right hd _
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hx (b*W))).mp
    rw [show d^2+(b*W+d)*(b*W)=(b*W)^2+d*(b*W+d) by ring]
    exact dvd_add hy (dvd_mul_of_dvd_right hx _)
  obtain ⟨C,hC⟩ := ht
  have hc : 0<C := Nat.pos_of_mul_pos_left (show 0<r*C by rw [←hC]; positivity)
  refine ⟨C,hc,by rw [he,Nat.add_sub_cancel_left,hC,mul_comm],?_,?_⟩
  · apply (Nat.dvd_add_left (show b∣4*q*b^2 from ⟨4*q*b,by ring⟩)).mp
    refine ⟨C*L+8*q*h,?_⟩
    rw [he] at hm ⊢
    linear_combination C*hm + 4*q*hC
  · have h2 : L*d^2 < b*(4*q*r) := by
      have h3 : d^2+b < b^2 := by nlinarith
      nlinarith [Nat.mul_lt_mul_of_pos_left h3 hL, Nat.le_mul_of_pos_left b hL,
        congrArg (b * ·) hm]
    rw [hC] at h2
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    convert h2 using 1 <;> ring

/-- If the old cofactor c is at most q, every reflected label aL
retaining L pays at least quadratic size. No direct label can retain L. -/
theorem cost (hq : 0<q) (hL : 0<L) (ha : 0<a) (hc : c≤q)
    (hco : (4*q).Coprime L) (hn : p+4*q=c*L) (hw : p+a*L=4*q*W) :
    p<a*L ∧ (∀ r : ℕ, r∣W^2 → a*L∣4*q*r+1 → L<4*q+2*(a+c)) := by
  obtain ⟨h,he⟩ := hco.dvd_of_dvd_mul_right
    (show 4*q∣(a+c)*L from ⟨W+1,by linear_combination hw-hn⟩)
  have hh := Nat.pos_of_mul_pos_left (show 0<4*q*h by omega)
  have hqh := Nat.le_mul_of_pos_right q hh
  have hW : W+1=h*L := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<4*q by omega)
    linear_combination hn - hw + L*he
  constructor
  · have hca : c≤a := by linarith only [he,hqh,hc]
    have := Nat.mul_le_mul_right L hca
    omega
  intro r hd hm
  obtain ⟨m,hm⟩ := hm
  have hb : h<a*m := by
    have hm' := Nat.pos_of_mul_pos_left (show 0<a*L*m by omega)
    have := Nat.le_mul_of_pos_right a hm'
    have hhq := Nat.le_mul_of_pos_left h hq
    linarith only [hhq,this,hqh,he,hc,hh]
  obtain ⟨C,hC,_,hd',hl⟩ := transport hL hh hb hW
    (show 4*q*r+1=a*m*L by rw [hm];ring) hd
  have ha' : a∣C+c*h := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right a h)).mp
    rw [show C+c*h+a*h=C+4*q*h^2 by linear_combination h*he]
    exact (Nat.dvd_mul_right a m).trans hd'
  have hb' := Nat.le_of_dvd (show 0<C+4*q*h^2 by omega) hd'
  have ha'' := Nat.le_of_dvd (show 0<C+c*h by omega) ha'
  have hC' : 2*q*h≤C := by linarith only [Nat.mul_le_mul_right h hc,ha'',he,hqh,hc]
  have hx : a*m ≤ C+2*h*C := by nlinarith [Nat.mul_le_mul_left (2*h) hC']
  have hy : 4*q+8*q*h ≤ 4*q+2*(a+c) := by linarith only [he,hqh,hc]
  apply Nat.lt_of_mul_lt_mul_left (a:=C)
  nlinarith only [hl,Nat.mul_le_mul_left (4*q) hx,Nat.mul_le_mul_left C hy]


/-- Both factors in a reflected mark are 3 modulo 4. Using both
at once bounds the longer label without a shortness assumption. -/
theorem long_bound {s : ℕ} (hp : 4≤p) (hm : p%4=1)
    (hw : p+s=4*q*W) (hd : r∣W^2) (hs : s∣4*q*r+1) : 2*s<p^2 := by
  obtain ⟨E,he⟩ := hd
  have hc : s.Coprime (4*q*r) := by
    apply Nat.Coprime.of_dvd_left hs
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hd' : s∣p^2+4*q*E := by
    apply hc.dvd_of_dvd_mul_left
    rw [show 4*q*r*(p^2+4*q*E)=(4*q*r+1)*p^2+s*(s+2*p) by
      symm
      linear_combination (16*q^2)*he + (p+s+4*q*W)*hw]
    exact dvd_add (dvd_mul_of_dvd_left hs _) (Nat.dvd_mul_right _ _)
  have h3 : s%4=3 := by rw [mul_assoc] at hw; omega
  have hm1 : 3*s ≤ 4*q*r+1 := by
    obtain ⟨m,hm'⟩ := hs
    have h : (s*m)%4=1 := by rw [←hm',mul_assoc];omega
    rw [Nat.mul_mod,h3] at h
    rw [hm',mul_comm]
    exact Nat.mul_le_mul_left s (by omega)
  have ht : 3*s ≤ p^2+4*q*E := by
    obtain ⟨t,ht⟩ := hd'
    have h : (s*t)%4=1 := by
      rw [←ht,mul_assoc,Nat.add_mod,sq,Nat.mul_mod,hm]
      omega
    rw [Nat.mul_mod,h3] at h
    rw [ht,mul_comm]
    exact Nat.mul_le_mul_left s (by omega)
  have hp' : 4*q*r*(4*q*E)=(p+s)^2 := by rw [hw, mul_pow,he]; ring
  by_contra! h
  have hs0 : 0<s := by omega
  have f : (8*s)*s ≤ (3*p^2+2*p+3)*s := by
    nlinarith only [Nat.mul_le_mul_right (4*q*E) hm1, Nat.mul_le_mul_left (3*s) ht, ht, hp']
  have := Nat.le_of_mul_le_mul_right f hs0
  nlinarith

/-- Even if p+4q itself is the forced negative prime, no multiple
can serve as a label for this q in either one-copy test. -/
theorem excluded {s : ℕ} (hp : 4≤p) (hm : p%4=1) (hq : 0<q)
    (hc : (4*q).Coprime (p+4*q)) (hw : p+s=4*q*W) (hd : r∣W^2)
    (hs : p+4*q∣s) : p<s ∧ ¬s∣4*q*r+1 := by
  obtain ⟨a,ha⟩ := hs
  rw [mul_comm] at ha
  subst s
  have ha' : 0<a := by
    by_contra! hz
    rw [show a=0 by omega,zero_mul,mul_assoc] at hw
    omega
  obtain ⟨hl,hb⟩ := cost hq (by omega) ha' (show 1≤q by omega) hc (by simp) hw
  refine ⟨hl,fun h => ?_⟩
  have h1 := hb r hd h
  have h2 := long_bound hp hm hw hd h
  have ht : p≤2*a+1 := by omega
  nlinarith only [h2,Nat.mul_le_mul_right p ht,Nat.mul_le_mul_left a hq,ht,ha']


/-- Neither full starting value at i = 1 can divide a successful label. -/
theorem neither {s : ℕ} (hp : 4≤p) (hm : p%4=1) (hq : 0<q)
    (hc : (4*q).Coprime (p+4*q)) (hw : p+s=4*q*W) (hd : r∣W^2)
    (hit : (s<p ∧ s∣4*q*r+p) ∨ s∣4*q*r+1) :
    ¬(p+4*q)∣s ∧ ¬(p^2+4*q)∣s := by
  constructor
  · intro hs
    obtain ⟨hl,hf⟩ := excluded hp hm hq hc hw hd hs
    exact hit.elim (fun h => (not_lt.mpr hl.le) h.1) hf
  · intro hs
    have hs0 : 0<s := by rw [mul_assoc] at hw; omega
    have := Nat.le_of_dvd hs0 hs
    rcases hit with h|h
    · nlinarith [h.1]
    · have := long_bound hp hm hw hd h
      omega

open scoped NumberTheorySymbols

/-- Both initial forms are prime. A different multiplier 18 works. -/
theorem control :
    Nat.Prime 1009 ∧ 1009%840=169 ∧ Nat.Prime 43 ∧ J(43 | 1009) = -1 ∧
    Nat.Prime (1009+4*43) ∧ Nat.Prime (1009^2+4*43) ∧
    1009+23=4*43*6 ∧ 6^2=2*18 ∧ 23∣4*43*2+1 := by
  norm_num

end ESC.CarryPrime
