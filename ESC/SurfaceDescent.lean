module

public import ESC.ElevenRescue

@[expose] public section

/-! Integral points of 7(A²+11B²)+1=528AB generate an unbounded
family in the exceptional branch rs = 44h² of the two-root test. -/

namespace ESC.SurfaceDescent

variable {a b x y u v p : ℕ}

structure Point (a b : ℕ) : Prop where
  le : a ≤ b
  left : a % 7 = 5
  right : b % 7 = 1
  conic : 7*(a^2+11*b^2)+1 = 528*a*b

private theorem invariant (he : 7*(a^2+11*b^2)+1 = 528*a*b)
    (hu : u^2 = 69157*v^2+1)
    (hx : x+264*v*a = u*a+77*v*b) (hy : y+7*v*a = u*b+264*v*b) :
    7*(x^2+11*y^2)+1 = 528*x*y := by
  have eq : (7:ℤ)*(a^2+11*(b:ℤ)^2)+1 = 528*a*b := by exact_mod_cast he
  have h : (u:ℤ)^2 = 69157*(v:ℤ)^2+1 := by exact_mod_cast hu
  have ex : (x:ℤ)+264*v*a = u*(a:ℤ)+77*v*b := by exact_mod_cast hx
  have ey : (y:ℤ)+7*v*a = u*(b:ℤ)+264*v*b := by exact_mod_cast hy
  have goal : (7:ℤ)*(x^2+11*(y:ℤ)^2)+1 = 528*x*y := by
    rw [eq_sub_of_add_eq ex,eq_sub_of_add_eq ey]
    linear_combination ((u:ℤ)^2 - 69157*(v:ℤ)^2)*eq - h
  exact_mod_cast goal

theorem step (h : Point a b) (hu : u^2 = 69157*v^2+1)
    (hu1 : u % 7 = 1) (hv : v % 7 = 0) (hu2 : 1 < u) :
    ∃ x y, Point x y ∧ b < y := by
  have hab := h.le
  have hb : 0 < b := by have := h.right; omega
  have hh : 264*a ≤ 77*b := by
    apply Nat.le_of_mul_le_mul_right _ hb
    nlinarith only [h.conic,Nat.pow_le_pow_left hab 2, show 1 ≤ b^2 by nlinarith]
  let x := u*a+77*v*b-264*v*a
  let y := u*b+264*v*b-7*v*a
  have hx : x+264*v*a = u*a+77*v*b := by
    apply Nat.sub_add_cancel
    linarith only [Nat.mul_le_mul_left v hh, Nat.zero_le (u*a)]
  have hy : y+7*v*a = u*b+264*v*b := by
    apply Nat.sub_add_cancel
    linarith only [Nat.mul_le_mul_left v hab,Nat.zero_le (u*b),Nat.zero_le (v*b)]
  refine ⟨x,y,⟨?_,?_,?_,invariant h.conic hu hx hy⟩,?_⟩
  · linarith only [hx,hy,Nat.mul_le_mul_left u hab,Nat.zero_le (v*b),Nat.zero_le (v*a)]
  · have e := congrArg (· % 7) hx
    rw [Nat.add_mod, Nat.add_mod (u*_), Nat.mul_mod u, hu1, Nat.mul_mod (_*v),
      Nat.mul_mod _ v,hv,Nat.mul_mod (_*v),Nat.mul_mod _ v,hv] at e
    have hl := h.left
    have hr := h.right
    simp only [mul_zero,zero_mul, Nat.zero_mod,one_mul,add_zero,Nat.mod_mod] at e
    omega
  · have e := congrArg (· % 7) hy
    rw [Nat.add_mod, Nat.add_mod (u*_), Nat.mul_mod u, hu1, Nat.mul_mod (_*v),
      Nat.mul_mod _ v,hv,Nat.mul_mod (_*v),Nat.mul_mod _ v,hv] at e
    have hl := h.left
    have hr := h.right
    simp only [mul_zero,zero_mul, Nat.zero_mod,one_mul,add_zero,Nat.mod_mod] at e
    omega
  · linarith only [hy,Nat.mul_le_mul_left v hab,Nat.zero_le (v*b),
      Nat.mul_lt_mul_of_pos_right hu2 hb]

theorem unbounded (N : ℕ) : ∃ a b, Point a b ∧ N < b := by
  induction N with
  | zero =>
    exact ⟨847546162195370760608777299187610531222046083,
      5800486895900917816521162908854119401418768088,⟨by decide,by decide,by decide,by decide⟩,
      by decide⟩
  | succ n ih =>
    obtain ⟨a,b,h,hb⟩ := ih
    obtain ⟨x,y,hs,hy⟩ := step (u:=1715651744366262669413873246572627369297324462176036632848798172096763500382351026874420396731476104580707015186170729721095022599121759749131544199718215520944298798050652203463323085652351)
      (v:=6523956602030245191512868843587742573683611998695688587354156101792169868745408548679300982677688907301563145873557838529142937342838617121751737729903337354865818860783970450129898622640)
      h (by decide) (by decide) (by decide) (by decide)
    exact ⟨x,y,hs,by omega⟩

structure Lift (L h r s : ℕ) : Prop where
  coprime : Nat.Coprime 7 L
  index : 7*L+1 = 4*h
  first : r ∣ h^2
  second : s ∣ h^2
  identity : r*s = 44*h^2
  opposite : L ∣ r+s
  left : (4*r)%7 = 3
  right : (4*s)%7 = 3

/-- No finite bound for the algebraic alternative before requiring primality of L. -/
theorem exceptional (N : ℕ) : ∃ L h r s, N < L ∧ Lift L h r s := by
  obtain ⟨a,b,H,hb⟩ := unbounded N
  have ha : a ≡ 5 [MOD 7] := H.left
  have hb' : b ≡ 1 [MOD 7] := H.right
  refine ⟨a^2+11*b^2,132*a*b,264*a^2,2904*b^2,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · nlinarith
  · have hr : (a^2+11*b^2)%7 = 1 :=
      (ha.pow 2).add ((hb'.pow 2).mul_left 11)
    rw [Nat.coprime_comm,Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,hr]
    simp
  · linarith only [H.conic]
  · exact ⟨66*b^2,by ring⟩
  · exact ⟨6*a^2,by ring⟩
  · ring
  · exact ⟨264,by ring⟩
  · exact ((ha.pow 2).mul_left 264).mul_left 4
  · exact ((hb'.pow 2).mul_left 2904).mul_left 4

variable {L h r s : ℕ}

/-- For composite L, either full orientation (not mixed signs) suffices. -/
theorem Lift.dual (H : Lift L h r s) (hp : p%7 = 4)
    (hor : L ∣ p+4*r ∨ L ∣ p+4*s) :
    ∃ d, d ∣ h^2 ∧ 4*h-1 ∣ p+4*d := by
  rw [show 4*h-1 = 7*L by have := H.index; omega]
  rcases hor with hl|hl
  · exact ⟨r,H.first,H.coprime.mul_dvd_of_dvd_of_dvd (by have := H.left; omega) hl⟩
  · exact ⟨s,H.second,H.coprime.mul_dvd_of_dvd_of_dvd (by have := H.right; omega) hl⟩

/-- If L is prime, the two orientations cover every root of -44. -/
theorem Lift.prime (H : Lift L h r s) (hp : p.Prime) (hc : p%12 = 1)
    (hp7 : p%7 = 4) (hl : L.Prime) (hn : L ∣ p^2+44) : QuickII (p/4) := by
  have hi := H.index
  have he : 4*h ≡ 1 [MOD L] := by
    rw [← hi]
    exact (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left L 7)).add_right 1
  apply ElevenRescue.two_roots (h:=h) hp hc hl hn H.coprime (by omega)
    (by omega) H.first H.second H.opposite
  · rw [show 16*r*s = 44*(4*h)^2 by linarith only [H.identity]]
    simpa using (he.pow 2).mul_left 44
  · have := H.left
    omega
  · have := H.right
    omega

end ESC.SurfaceDescent
