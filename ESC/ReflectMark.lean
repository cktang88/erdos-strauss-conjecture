module

public import ESC.SquareRow

@[expose] public section

/-! Short representatives of both orientations with a prescribed prime. -/

namespace ESC.ReflectMark
open Exchange
open scoped NumberTheorySymbols

variable {M ρ q e : ℕ}

/-- A mark in reduced coordinates. The orientation is given by a. -/
structure Pair (M : ℕ) where
  a : ℕ
  v : ℕ
  d : ℕ
  u : ℕ
  m : ℕ
  mod4 : m%4=3
  prod : (4*M+1)*m+1=4*d*v*a
  sum : a+v=u*m
  cop : a.Coprime u

namespace Pair

variable (f : Pair M)

def j (f : Pair M) := f.u*f.a*f.d-M
def div (f : Pair M) := f.a^2*f.d

theorem pos : 0 < f.a ∧ 0 < f.v ∧ 0 < f.d ∧ 0 < f.u ∧ 0 < f.m := by
  have hp := f.prod
  have hs := f.sum
  have h := Nat.pos_of_mul_pos_right (show 0 < 4*f.d*f.v*f.a by omega)
  have ha := Nat.pos_of_mul_pos_left (show 0 < 4*f.d*f.v*f.a by omega)
  have hs' : 0 < f.u*f.m := by omega
  exact ⟨ha,Nat.pos_of_mul_pos_left h,Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h),
    Nat.pos_of_mul_pos_right hs',Nat.pos_of_mul_pos_left hs'⟩

def flip (f : Pair M) : Pair M where
  a := f.v
  v := f.a
  d := f.d
  u := f.u
  m := f.m
  mod4 := f.mod4
  prod := by rw [f.prod];ring
  sum := by rw [add_comm,f.sum]
  cop := by
    let g := f.v.gcd f.u
    have hv : g ∣ f.v := Nat.gcd_dvd_left ..
    have hu : g ∣ f.u := Nat.gcd_dvd_right ..
    have ha := (Nat.dvd_add_left hv).mp
      (show g ∣ f.a+f.v by rw [f.sum];exact dvd_mul_of_dvd_left hu _)
    exact Nat.dvd_one.mp (f.cop.gcd_eq_one ▸ (Nat.dvd_gcd ha hu : g ∣ f.a.gcd f.u))

theorem involutive : Function.Involutive (@flip M) := fun _ => rfl

theorem row : M+f.j=f.u*f.a*f.d ∧ 0 < f.j ∧
    (4*f.j-1)*f.m=4*f.div+1 := by
  have h : (4*M+1)*f.m+(4*f.div+1)=4*(f.u*f.a*f.d)*f.m := by
    unfold div
    linear_combination f.prod + 4*f.a*f.d*f.sum
  have hlt : M < f.u*f.a*f.d := by
    by_contra! hle
    have := Nat.mul_le_mul_right f.m (Nat.mul_le_mul_left 4 hle)
    rw [add_mul,one_mul] at h
    omega
  have hj : M+f.j=f.u*f.a*f.d := by unfold j;omega
  have hj0 : 0 < f.j := by omega
  refine ⟨hj,hj0,?_⟩
  have he : 4*f.j-1+1=4*f.j := by omega
  linear_combination f.m*he + (4*f.m)*hj - h

theorem marked : Marked M f.j f.div := by
  obtain ⟨hx,hj,hs⟩ := f.row
  have hc : (4*f.j-1).Coprime 4 :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*f.j)).mpr
      (Nat.coprime_one_left _)).of_dvd_right (Nat.dvd_mul_right ..)
  refine ⟨⟨f.u^2*f.d,by rw [hx];unfold div;ring⟩,hc.dvd_of_dvd_mul_left ?_⟩
  exact ⟨f.m+1,by rw [mul_add _ f.m,mul_one,hs];omega⟩

theorem cop_av : f.a.Coprime f.v := by
  have hc : f.a.Coprime f.m :=
    ((show f.m.Coprime ((4*M+1)*f.m+1) by simp).of_dvd_right
      ⟨4*f.d*f.v,by rw [f.prod,mul_comm f.a]⟩).symm
  rw [← Nat.coprime_self_add_right,f.sum]
  exact f.cop.mul_right hc

theorem ne : f.a ≠ f.v := by
  intro h
  have ha : f.a=1 := f.cop_av.eq_one_of_dvd (by rw [h])
  have hs := f.sum
  have hm := f.mod4
  have hu := f.pos.2.2.2.1
  have := Nat.le_mul_of_pos_left f.m hu
  omega

theorem short : f.j ≤ M ↔ f.a < f.v := by
  obtain ⟨ha,hv,hd,_,hm⟩ := f.pos
  obtain ⟨_,hj,hs⟩ := f.row
  unfold div at hs
  have he := f.prod
  have h : f.a < f.v → 4*f.j-1 < 4*M+1 := by
    intro hlt
    have h1 := Nat.mul_le_mul_left (4*f.d*f.a) (show f.a+1 ≤ f.v by omega)
    have h2 := Nat.le_mul_of_pos_right 4 (Nat.mul_pos hd ha)
    exact lt_of_mul_lt_mul_right (by nlinarith only [h1,h2,hs,he] :
      (4*f.j-1)*f.m < (4*M+1)*f.m) (by omega)
  constructor
  · intro hle
    rcases lt_or_gt_of_ne f.ne with hlt|hgt
    · exact hlt
    have h1 := Nat.mul_le_mul_left (4*f.d*f.a) hgt.le
    have h2 := Nat.mul_le_mul_right f.m (show 4*f.j-1 ≤ 4*M+1 by omega)
    nlinarith only [h1,h2,hs,he]
  · intro hlt
    have := h hlt
    omega

/-- Explicit decoding from the index and divisor. In particular the
involution is well defined on the marks themselves. -/
theorem read :
    f.a = f.div / (f.div.gcd (M+f.j)) ∧ f.d = f.div / f.a^2 ∧
    f.u = (M+f.j)/(f.a*f.d) ∧ f.m = (4*f.div+1)/(4*f.j-1) ∧
    f.v = f.u*f.m-f.a := by
  obtain ⟨ha,_,hd,_,_⟩ := f.pos
  obtain ⟨hx,hj,hs⟩ := f.row
  refine ⟨?_,?_,?_,?_,by rw [← f.sum];omega⟩
  · rw [hx,show f.div=f.a*(f.a*f.d) by unfold div;ring,mul_assoc f.u,
      Nat.gcd_mul_right,f.cop.gcd_eq_one,one_mul,Nat.mul_div_cancel _ (by positivity)]
  · unfold div
    rw [Nat.mul_div_cancel_left _ (by positivity)]
  · rw [hx,mul_assoc,Nat.mul_div_cancel _ (by positivity)]
  · rw [← hs,Nat.mul_div_cancel_left _ (by omega)]

/-- The prescribed prime is removed once from the row and e times from
the divisor. In particular, the remaining divisor still fits the square. -/
def Reserves (f : Pair M) (q e : ℕ) : Prop :=
  ∃ W r, M+f.j=q*W ∧ f.div=q^e*r ∧ r ∣ W^2

theorem one (hq : q.Prime) : f.Reserves q 1 ↔ q ∣ f.d := by
  have hx := f.row.1
  constructor
  · rintro ⟨W,r,hW,hr,E,hE⟩
    rw [pow_one] at hr
    have hρ : 0 < f.div := Nat.pos_of_dvd_of_pos f.marked.1
      (by have := f.row.2.1;positivity)
    have he : f.u^2*f.d=q*E := by
      apply Nat.eq_of_mul_eq_mul_left hρ
      calc
        _ = (M+f.j)^2 := by rw [hx];unfold div;ring
        _ = _ := by rw [hW,mul_pow,hE,hr];ring
    by_contra hn
    have ha := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp
      (show q ∣ f.a^2*f.d from ⟨r,hr⟩)).resolve_right hn)
    have hu := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp
      (show q ∣ f.u^2*f.d from ⟨E,he⟩)).resolve_right hn)
    exact hq.ne_one (Nat.dvd_one.mp (f.cop.gcd_eq_one ▸
      (Nat.dvd_gcd ha hu : q ∣ f.a.gcd f.u)))
  · rintro ⟨D,hD⟩
    exact ⟨f.u*f.a*D,f.a^2*D,by rw [hx,hD];ring,
      by unfold div;rw [hD];ring,⟨f.u^2*D,by ring⟩⟩

theorem two (hq : q.Prime) : f.Reserves q 2 ↔ q ∣ f.a ∨ q^2 ∣ f.d := by
  have hx := f.row.1
  constructor
  · rintro ⟨W,r,_,hr,_⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    exact ((hq.coprime_iff_not_dvd.mpr hn).pow_left 2 |>.pow_right 2).dvd_of_dvd_mul_left
      (show q^2 ∣ f.a^2*f.d from ⟨r,hr⟩)
  · rintro (⟨A,hA⟩ | ⟨D,hD⟩)
    · exact ⟨f.u*A*f.d,A^2*f.d,by rw [hx,hA];ring,
        by unfold div;rw [hA];ring,⟨f.u^2*f.d,by ring⟩⟩
    · exact ⟨f.u*f.a*q*D,f.a^2*D,by rw [hx,hD];ring,
        by unfold div;rw [hD];ring,⟨f.u^2*q^2*D,by ring⟩⟩
end Pair

variable {j : ℕ}

theorem decode (hj : 0 < j) (h : Marked M j ρ) :
    ∃ f : Pair M, f.j=j ∧ f.div=ρ := by
  obtain ⟨a,d,u,_,_,_,hc,hr,hx⟩ := ResidualMark.factor hj h
  obtain ⟨m,v,hm,_,he,hs⟩ := ResidualMark.decode hj h hr hx
  exact ⟨⟨a,v,d,u,m,hm,he,hs,hc⟩,by change u*a*d-M=j;omega,hr.symm⟩

/-- Unrestricted reflected search. No bound on W or s enters here. -/
def Reflected (M q e : ℕ) : Prop :=
  ∃ W s r, 4*M+1+s=4*q*W ∧ r ∣ W^2 ∧ s ∣ 4*(q^e*r)+1

theorem reflected_iff (he : e ≤ 2) :
    Reflected M q e ↔ ∃ f : Pair M, f.Reserves q e := by
  constructor
  · rintro ⟨W,s,r,hW,hr,hs⟩
    rw [mul_assoc] at hW
    let j := (s+1)/4
    have hj : 0 < j := by unfold j;omega
    have hj' : 4*j-1=s := by unfold j;omega
    have hx : M+j=q*W := by omega
    have hc : (4*j-1).Coprime 4 :=
      ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*j)).mpr
        (Nat.coprime_one_left _)).of_dvd_right (Nat.dvd_mul_right ..)
    have mk : Marked M j (q^e*r) := by
      refine ⟨?_,hc.dvd_of_dvd_mul_left ?_⟩
      · rw [hx,mul_pow]
        exact Nat.mul_dvd_mul (pow_dvd_pow q he) hr
      · rw [show 4*(j+q^e*r)=4*j-1+(4*(q^e*r)+1) by omega,hj']
        exact dvd_add dvd_rfl hs
    obtain ⟨f,hf,hg⟩ := decode hj mk
    exact ⟨f,W,r,by rw [hf,hx],hg,hr⟩
  · rintro ⟨f,W,r,hW,hr,hf⟩
    have hj := f.row.2.1
    exact ⟨W,4*f.j-1,r,by rw [mul_assoc,← hW];omega,hf,
      f.m,by rw [← hr,f.row.2.2]⟩

/-- Deterministic finite test. The second orientation only needs v. -/
def Check (M j ρ q e : ℕ) : Prop :=
  let a := ρ / (ρ.gcd (M+j))
  let d := ρ/a^2
  let u := (M+j)/(a*d)
  let m := (4*ρ+1)/(4*j-1)
  let v := u*m-a
  if e=1 then q ∣ d else q ∣ a ∨ q ∣ v ∨ q^2 ∣ d

theorem Pair.check (f : Pair M) (hq : q.Prime) (he : e=1 ∨ e=2) :
    Check M f.j f.div q e ↔ f.Reserves q e ∨ f.flip.Reserves q e := by
  obtain ⟨ha,hd,hu,hm,hv⟩ := f.read
  unfold Check
  dsimp only
  rw [← ha,← hd,← hu,← hm,← hv]
  rcases he with rfl|rfl
  · rw [f.one hq,f.flip.one hq]
    simp only [ite_true,Pair.flip,or_self]
  · rw [f.two hq,f.flip.two hq]
    simp only [show (2:ℕ) ≠ 1 by decide,ite_false,Pair.flip]
    tauto

/-- Exact short criterion for each prescribed prime and each exponent. -/
theorem short_iff (hq : q.Prime) (he : e=1 ∨ e=2) :
    Reflected M q e ↔ ∃ j, 0 < j ∧ j ≤ M ∧ ∃ ρ, Marked M j ρ ∧ Check M j ρ q e := by
  rw [reflected_iff (by omega : e ≤ 2)]
  constructor
  · rintro ⟨f,hf⟩
    rcases lt_or_gt_of_ne f.ne with ha|hv
    · exact ⟨f.j,f.row.2.1,f.short.mpr ha,f.div,f.marked,(f.check hq he).mpr (.inl hf)⟩
    · exact ⟨f.flip.j,f.flip.row.2.1,f.flip.short.mpr hv,f.flip.div,f.flip.marked,
        (f.flip.check hq he).mpr (.inr hf)⟩
  · rintro ⟨j,hj,_,ρ,h,hc⟩
    obtain ⟨f,rfl,rfl⟩ := decode hj h
    exact ((f.check hq he).mp hc).elim (fun hr => ⟨f,hr⟩) (fun hr => ⟨f.flip,hr⟩)

/-- In either exponent the prime can occur in any one of a, d or v. -/
theorem either_iff (hq : q.Prime) :
    Reflected M q 1 ∨ Reflected M q 2 ↔
    ∃ f : Pair M, f.j ≤ M ∧ (q ∣ f.a ∨ q ∣ f.d ∨ q ∣ f.v) := by
  rw [short_iff hq (.inl rfl),short_iff hq (.inr rfl)]
  constructor
  · rintro (⟨j,hj,hs,ρ,h,hc⟩ | ⟨j,hj,hs,ρ,h,hc⟩)
    · obtain ⟨f,rfl,rfl⟩ := decode hj h
      have h' := (f.check hq (.inl rfl)).mp hc
      rw [f.one hq,f.flip.one hq] at h'
      exact ⟨f,hs,.inr (.inl (h'.elim id id))⟩
    · obtain ⟨f,rfl,rfl⟩ := decode hj h
      have h' := (f.check hq (.inr rfl)).mp hc
      rw [f.two hq,f.flip.two hq] at h'
      refine ⟨f,hs,?_⟩
      rcases h' with (ha|hd)|(hv|hd)
      · exact .inl ha
      · exact .inr (.inl ((dvd_pow_self q (by decide : 2≠0)).trans hd))
      · exact .inr (.inr hv)
      · exact .inr (.inl ((dvd_pow_self q (by decide : 2≠0)).trans hd))
  · rintro ⟨f,hs,ha|hd|hv⟩
    · exact .inr ⟨f.j,f.row.2.1,hs,f.div,f.marked,
        (f.check hq (.inr rfl)).mpr (.inl ((f.two hq).mpr (.inl ha)))⟩
    · exact .inl ⟨f.j,f.row.2.1,hs,f.div,f.marked,
        (f.check hq (.inl rfl)).mpr (.inl ((f.one hq).mpr hd))⟩
    · exact .inr ⟨f.j,f.row.2.1,hs,f.div,f.marked,
        (f.check hq (.inr rfl)).mpr (.inr ((f.flip.two hq).mpr (.inl hv)))⟩

/-- Once both exponents are admitted only the reciprocal modulus matters.
The quotient below is an integer on every mark. -/
theorem offset_iff (hq : q.Prime) :
    Reflected M q 1 ∨ Reflected M q 2 ↔
    ∃ j, 0 < j ∧ j ≤ M ∧ ∃ ρ, Marked M j ρ ∧
      q ∣ ((4*M+1)*((4*ρ+1)/(4*j-1))+1)/4 := by
  have aux (f : Pair M) :
      q ∣ ((4*M+1)*((4*f.div+1)/(4*f.j-1))+1)/4 ↔
      q ∣ f.a ∨ q ∣ f.d ∨ q ∣ f.v := by
    rw [← f.read.2.2.2.1,f.prod,show 4*f.d*f.v*f.a=4*(f.a*(f.d*f.v)) by ring,
      Nat.mul_div_cancel_left _ (by decide),hq.dvd_mul,hq.dvd_mul]
  rw [either_iff hq]
  constructor
  · rintro ⟨f,hs,hq⟩
    exact ⟨f.j,f.row.2.1,hs,f.div,f.marked,(aux f).mpr hq⟩
  · rintro ⟨j,hj,hs,ρ,h,hq⟩
    obtain ⟨f,rfl,rfl⟩ := decode hj h
    exact ⟨f,hs,(aux f).mp hq⟩

/-- A reflected hit in either exponent is sufficient unconditionally. -/
theorem Reflected.solve (hq : q.Prime) (he : e=1 ∨ e=2) (h : Reflected M q e) :
    Sol (4*M+1) := by
  obtain ⟨j,hj,hs,ρ,hρ,_⟩ := (short_iff hq he).mp h
  obtain ⟨_,_,_,_,_,_,_,H,_⟩ := hρ.attain hj hs
  exact H.solve

/-- The divisor alone determines all fields, using uniqueness of the index. -/
theorem Pair.div_injective : Function.Injective (@Pair.div M) := by
  intro f g he
  have hj := f.marked.unique (he.symm ▸ g.marked) f.row.2.1 g.row.2.1
  obtain ⟨ha,hd,hu,hm,hv⟩ := f.read
  obtain ⟨ha',hd',hu',hm',hv'⟩ := g.read
  rw [he,hj,← ha'] at ha
  rw [he,ha,← hd'] at hd
  rw [hj,ha,hd,← hu'] at hu
  rw [he,hj,← hm'] at hm
  rw [hu,hm,ha,← hv'] at hv
  cases f
  cases g
  simp only [Pair.mk.injEq]
  exact ⟨ha,hv,hd,hu,hm⟩

/-- The prescribed prime need not divide either of the opposite factors.
A factor of the entire row suffices when either exponent is allowed. -/
theorem reciprocal_iff (hq : q.Prime) :
    Reflected M q 1 ∨ Reflected M q 2 ↔
    ∃ m, Unitary.Opposite (4*M+1) m ∧ q ∣ ((4*M+1)*m+1)/4 := by
  rw [either_iff hq]
  constructor
  · rintro ⟨f,_,hf⟩
    refine ⟨f.m,⟨f.v,f.d,f.a,f.prod,⟨f.u,by rw [add_comm,f.sum,mul_comm]⟩⟩,?_⟩
    rw [f.prod,show 4*f.d*f.v*f.a=4*(f.a*(f.d*f.v)) by ring,
      Nat.mul_div_cancel_left _ (by decide),hq.dvd_mul,hq.dvd_mul]
    exact hf
  · rintro ⟨m,ho,hd⟩
    have hm : m%4=3 := by
      obtain ⟨a,d,b,he,_⟩ := ho
      have h4 : 4 ∣ (4*M+1)*m+1 := ⟨d*a*b,by rw [he];ring⟩
      rw [show (4*M+1)*m+1=4*(M*m)+m+1 by ring] at h4
      omega
    obtain ⟨a,d,v,hav,hc,he,u,hu⟩ := Unitary.normalize hm ho
    have hcu := (Nat.coprime_self_add_right.mpr hc).of_dvd_right
      (show u ∣ a+v from ⟨m,by rw [hu,mul_comm]⟩)
    let f : Pair M := ⟨a,v,d,u,m,hm,by rw [he];ring,by rw [hu,mul_comm],hcu⟩
    rw [he,show 4*d*a*v=4*(a*(d*v)) by ring,
      Nat.mul_div_cancel_left _ (by decide),hq.dvd_mul,hq.dvd_mul] at hd
    exact ⟨f,f.short.mpr hav,hd⟩

/-- Without prescribing q there is always a negative prime in the common
factor d. It works with one copy on the short orientation. -/
theorem supply (f : Pair M) :
    ∃ q W s r : ℕ, q.Prime ∧ J(q | 4*M+1) = -1 ∧ 4*M+1+s=4*q*W ∧
      r ∣ W^2 ∧ s < 4*M+1 ∧ s ∣ 4*(q*r)+1 := by
  obtain ⟨g,hg⟩ : ∃ g : Pair M, g.j ≤ M := by
    rcases lt_or_gt_of_ne f.ne with ha|hv
    · exact ⟨f,f.short.mpr ha⟩
    · exact ⟨f.flip,f.flip.short.mpr hv⟩
  obtain ⟨hx,hj,hs⟩ := g.row
  have he : 4*g.j-1+(4*M+1)=4*(g.u*g.a*g.d) := by omega
  have hn := typeI_sign (a:=g.a) (e:=g.m) (by omega : (4*M+1)%4=1) g.pos.2.2.1
    (show 4*g.d ∣ 4*g.j-1+(4*M+1) from ⟨g.u*g.a,by rw [he];ring⟩)
    (by rw [hs];unfold Pair.div;ring)
  obtain ⟨q,hq,hd,hq'⟩ := GlobalII.negative_prime g.pos.2.2.1 hn
  obtain ⟨W,r,hW,hr,hr'⟩ := (g.one hq).mpr hd
  rw [pow_one] at hr
  exact ⟨q,W,4*g.j-1,r,hq,hq',by rw [mul_assoc,← hW];omega,hr',by omega,
    g.m,by rw [← hr,hs]⟩

/-- Both tests now use short rows, with just one copy on the reflected side. -/
def ShortHit (M : ℕ) : Prop :=
  ∃ q W s r, SquareRow.Base (4*M+1) q W s r ∧ s < 4*M+1 ∧
    (s ∣ 4*(q^2*r)+(4*M+1) ∨ s ∣ 4*(q*r)+1)

theorem exact (hp : (4*M+1).Prime) (hm : Mordell (4*M+1)) :
    Sol (4*M+1) ↔ ShortHit M := by
  constructor
  · intro h
    obtain ⟨q,W,s,r,b,hb⟩ := (SquareRow.exact hp hm).mp h
    rcases hb with ⟨hs,hd⟩|hd
    · exact ⟨q,W,s,r,b,hs,.inl hd⟩
    obtain ⟨f,_⟩ := (reflected_iff (by decide : 2 ≤ 2)).mp
      (show Reflected M q 2 from ⟨W,s,r,b.row,b.factor,hd⟩)
    obtain ⟨q',W',s',r',hq,hn,hw,hr,hs,hit⟩ := supply f
    exact ⟨q',W',s',r',⟨hq,hn,hw,hr⟩,hs,.inr hit⟩
  · rintro ⟨q,W,s,r,b,hs,hd|hd⟩
    · exact SquareRow.Hit.sol hp hm ⟨q,W,s,r,b,.inl ⟨hs,hd⟩⟩
    exact Reflected.solve b.prime (.inl rfl)
      ⟨W,s,r,b.row,b.factor,by rw [pow_one];exact hd⟩

theorem conjecture_iff :
    Conjecture ↔ ∀ M, (4*M+1).Prime → Mordell (4*M+1) → ShortHit M := by
  rw [SquareRow.conjecture_iff]
  exact forall_congr' fun M => forall_congr' fun hp => forall_congr' fun hm =>
    (SquareRow.exact hp hm).symm.trans (exact hp hm)

end ESC.ReflectMark
