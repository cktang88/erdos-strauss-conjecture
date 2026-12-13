module

public import ESC.Origins

@[expose] public section

/-! Exchange a Type I label at p for Type II at L*A. The dual modulus
can always be chosen below p, even when L*A itself is large. -/
namespace ESC.Exchange
open Origins
open scoped NumberTheorySymbols

variable {p m w L A n D s t u v : ℕ}

/-- Remove a part of the modulus where p equals one. -/
theorem exchange (hm : 0 < m) (hp : p=1+m*w) :
    (s*t=m*L*(n*A)+1 ∧ m*L ∣ s+p) ↔
    ∃ u v, s+1=m*u ∧ t+1=m*v ∧ m*u*v=L*A*n+u+v ∧ L ∣ w+u := by
  constructor
  · rintro ⟨hst,hp'⟩
    have hd : m ∣ s+1 := by
      apply (Nat.dvd_add_left (Nat.dvd_mul_right m w)).mp
      rw [add_assoc,← hp]
      exact (Nat.dvd_mul_right ..).trans hp'
    obtain ⟨u,hu⟩ := hd
    have hd' : m ∣ t+1 := by
      apply (Nat.dvd_add_right (show m ∣ m*L*(n*A) from ⟨L*(n*A),by ring⟩)).mp
      exact ⟨u*t,by linear_combination t*hu - hst⟩
    obtain ⟨v,hv⟩ := hd'
    refine ⟨u,v,hu,hv,?_,Nat.dvd_of_mul_dvd_mul_left hm ?_⟩
    · apply Nat.eq_of_mul_eq_mul_left hm
      linear_combination hst - t*hu - m*u*hv + hv
    · rwa [show m*(w+u)=s+p by symm;linear_combination hp+hu]
  · rintro ⟨u,v,hu,hv,he,hd⟩
    refine ⟨?_,?_⟩
    · linear_combination t*hu + m*u*hv + m*he - hv
    · rw [show s+p=m*(w+u) by linear_combination hp+hu]
      exact Nat.mul_dvd_mul (dvd_refl m) hd

/-- The maximal common part is 4 n D since L and w are coprime. -/
structure Route (p L A n D w u v : ℕ) : Prop where
  level : 0 < L
  scale : 0 < A
  factor : A ∣ L
  first : 0 < n
  coeff : 0 < D
  left : 0 < u
  right : 0 < v
  input : p=1+4*n*D*w
  reduced : L.Coprime w
  row : 4*n*D*u*v=L*A*n+u+v
  mark : L ∣ w+u
  short : 4*n*D*u ≤ p

def Via (p : ℕ) : Prop := ∃ L A n D w u v, Route p L A n D w u v

theorem Route.auxiliary (h : Route p L A n D w u v) :
    Sol (L*A) ∧ ∃ R g e, Seed R g u n D e ∧ R*g < p ∧
      R*g ∣ u+(L*A)*n ∧ J((L*A:ℕ) | R) = -1 := by
  have hn := h.first
  have hd := h.coeff
  have hu := h.left
  have hl := h.level
  have ha := h.scale
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*n*D*u ≠ 0 by positivity)
  have hs' : 4*n*D*u=s+1 := hs
  have hv : s*v=L*A*n+u := by linear_combination h.row - v*hs'
  obtain ⟨R,g,e,hr,H⟩ := normalize hu hn hd (show s+1=4*D*u*n by rw [← hs'];ring)
  have hit : R*g ∣ u+(L*A)*n := ⟨v,by rw [← hr,hv,add_comm]⟩
  exact ⟨sol_of_sieve_divisor (by positivity) hu hn (one_dvd _)
    ⟨v,by rw [mul_comm n,hv]⟩ ⟨D,by rw [← hs'];ring⟩,
    R,g,e,H,by have := h.short;omega,hit,H.target_sign hit⟩

theorem Route.solve (h : Route p L A n D w u v) : Sol p := by
  have hn := h.first
  have hd := h.coeff
  have hl := h.level
  have ha := h.scale
  have hu := h.left
  have hv := h.right
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*n*D*u ≠ 0 by positivity)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*n*D*v ≠ 0 by positivity)
  obtain ⟨he,⟨z,hz⟩⟩ := (exchange (by positivity) h.input (s:=s) (t:=t)
    (L:=L) (n:=n) (A:=A)).mpr ⟨u,v,hs.symm,ht.symm,h.row,h.mark⟩
  have hp : 0 < p := by have := h.input;omega
  have hz' : 0 < z := Nat.pos_of_mul_pos_left (show 0 < 4*n*D*L*z by omega)
  apply sol_of_sieve_divisor (s:=s) hp hz' (show 0 < n*A by positivity) (dvd_refl p)
  · apply (Nat.dvd_add_right (Nat.dvd_mul_right s (n*A))).mp
    exact ⟨z*t,by linear_combination (n*A)*hz - z*he⟩
  · obtain ⟨B,hB⟩ := h.factor
    exact ⟨D*B,by rw [hz,hB];ring⟩

theorem via_of_tight (hp : p%4=1) (h : TightI p) : Via p := by
  obtain ⟨z,a,s,b,d,t,_,ha,hs,hd,hsp,_,hz,_,he,_⟩ := h
  obtain ⟨k,L,w,hk,hc,hL,hw⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (p/4) (show 0 < a*d by positivity))
  obtain ⟨n,D,⟨A,ha'⟩,hD,hk'⟩ := Nat.dvd_mul.mp (show k ∣ a*d from ⟨L,by rw [hL,mul_comm]⟩)
  have hn := Nat.pos_of_mul_pos_right (ha' ▸ ha : 0 < n*A)
  have hA := Nat.pos_of_mul_pos_left (ha' ▸ ha : 0 < n*A)
  have hd' := Nat.pos_of_mul_pos_left (hk'.symm ▸ hk : 0 < n*D)
  have hL' := Nat.pos_of_mul_pos_right (show 0 < L*k by rw [← hL];positivity)
  have hfac : A ∣ L := by
    obtain ⟨B,hB⟩ := hD
    refine ⟨B,Nat.eq_of_mul_eq_mul_right hk ?_⟩
    rw [← hL,ha',hB,← hk']
    ring
  have hp' : p=1+4*n*D*w := by rw [show 4*n*D*w=4*(w*k) by rw [← hk'];ring];omega
  have hm : 4*n*D*L=4*a*d := by rw [show 4*n*D*L=4*(L*k) by rw [← hk'];ring,← hL];ring
  obtain ⟨u,v,hu,hv,hr,hmk⟩ := (exchange (by positivity) hp' (n:=n)
    (s:=s) (t:=t) (A:=A) (L:=L)).mp ⟨by rw [hm,← ha',he];ring,
      ⟨z,by rw [hm,hz];ring⟩⟩
  exact ⟨L,A,n,D,w,u,v,hL',hA,hfac,hn,hd',
    Nat.pos_of_mul_pos_left (show 0 < 4*n*D*u by omega),
    Nat.pos_of_mul_pos_left (show 0 < 4*n*D*v by omega),hp',hc,hr,hmk,by omega⟩

theorem exact (hp : p.Prime) (hc : p%12=1) : Sol p ↔ Incoming p ∨ Via p := by
  have he : 4*(p/4)+1=p := by omega
  have ht := quick_or_tight (show (4*(p/4)+1).Prime by rwa [he]) (by omega)
  rw [he] at ht
  rw [incoming_iff hp hc]
  constructor
  · intro h
    exact (ht.mp h).imp_right (via_of_tight (by omega))
  · rintro (h|⟨_,_,_,_,_,_,_,h⟩)
    · exact ht.mpr (.inl h)
    · exact h.solve

end ESC.Exchange
