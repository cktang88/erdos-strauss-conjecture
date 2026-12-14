module

public import ESC.ScaledFrame

@[expose] public section

/-! Missing the two rows at three forces two norms differing by two after scaling.
They give an integral matrix of determinant two, with fixed weighted norm. -/
namespace ESC.PairedNorm

open scoped NumberTheorySymbols

variable {p n m : ℕ}

def Norm (n : ℕ) : Prop := ∃ x y : ℤ, x^2+3*y^2=n

private theorem root (hp : p.Prime) (hm : p%3=1) :
    ∃ z : ZMod p, z^2 = -3 := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hn : 3 < p := by have := hp.two_le; omega
  have hc : J(p | 3) = 1 := by
    rw [← jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq p 3)),hm]
    norm_num
  have hs : legendreSym p (-((3:ℕ):ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.neg _ ho]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h|h
    · rw [ZMod.χ₄_nat_one_mod_four h,
        ←jacobiSym.quadratic_reciprocity_one_mod_four h (by decide : Odd 3),hc,one_mul]
    · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul,
        ←jacobiSym.quadratic_reciprocity_three_mod_four h (by decide : 3%4=3),hc]
  have hz : (↑(-((3:ℕ):ℤ)):ZMod p) ≠ 0 := by
    rw [Int.cast_neg,neg_ne_zero,Int.cast_natCast]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hn ((ZMod.natCast_eq_zero_iff ..).mp h)
  obtain ⟨z,hz'⟩ := (legendreSym.eq_one_iff _ hz).mp hs
  exact ⟨z,by simpa [sq] using hz'.symm⟩

private theorem short (hp : p.Prime) (z : ZMod p) (hz : z^2 = -3) :
    ∃ x y : ℤ, 0 < x^2+3*y^2 ∧ x^2+3*y^2 < 4*p ∧ (p:ℤ) ∣ x^2+3*y^2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p := fun u =>
    u.1.val + z * u.2.val
  obtain ⟨u,v,huv,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa [ZMod.card] using Nat.lt_succ_sqrt p)
  let x : ℤ := u.1.val - (v.1.val : ℤ)
  let y : ℤ := u.2.val - (v.2.val : ℤ)
  have he : (x:ZMod p) = -z*(y:ZMod p) := by
    unfold x y
    push_cast
    unfold f at h
    linear_combination h
  have hd : (p:ℤ) ∣ x^2+3*y^2 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [he,mul_pow,neg_sq,hz]
    ring
  have hb : (p.sqrt:ℤ)^2 < p := by
    have hlt : p.sqrt*p.sqrt < p := by
      apply lt_of_le_of_ne (Nat.sqrt_le p)
      intro hh
      have hk := (hp.eq_one_or_self_of_dvd _ (show p.sqrt ∣ p from ⟨p.sqrt,hh.symm⟩))
      have := hp.two_le
      rcases hk with hk|hk <;> nlinarith
    exact_mod_cast (show p.sqrt^2 < p by rwa [sq])
  have hl (i j : Fin (p.sqrt+1)) : ((i.val:ℤ)-j.val)^2 < p := by
    have h1 : (i.val:ℤ)-j.val ≤ p.sqrt := by omega
    have h2 : -(p.sqrt:ℤ) ≤ (i.val:ℤ)-j.val := by omega
    nlinarith
  refine ⟨x,y,?_,?_,hd⟩
  · by_contra! h0
    have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    unfold x at hx
    unfold y at hy
    exact huv (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact by linarith only [show x^2 < p from hl u.1 v.1,show y^2 < p from hl u.2 v.2]

theorem prime (hp : p.Prime) (hm : p%3=1) : Norm p := by
  obtain ⟨z,hz⟩ := root hp hm
  obtain ⟨x,y,hpos,hlt,k,hk⟩ := short hp z hz
  have h : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hb : 1 ≤ k ∧ k < 4 := by
    constructor
    · by_contra! he
      nlinarith [show k ≤ 0 by omega]
    · nlinarith
  have h3 : (p:ℤ)%3=1 := by omega
  have hx : x^2%3=0 ∨ x^2%3=1 := by
    rw [sq,Int.mul_emod]
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with hh|hh|hh <;> rw [hh] <;> decide
  have he := congrArg (· % 3) hk
  rw [Int.add_emod,Int.mul_emod 3,Int.mul_emod (p:ℤ),h3] at he
  rcases (show k=1 ∨ k=3 ∧ x^2%3=0 by omega) with h1|⟨h1,h2⟩
  · exact ⟨x,y,by simpa [h1] using hk⟩
  have hdiv : 3 ∣ x := Int.prime_three.dvd_of_dvd_pow (Int.dvd_of_emod_eq_zero h2)
  obtain ⟨w,rfl⟩ := hdiv
  exact ⟨y,w,by rw [h1] at hk; nlinarith only [hk]⟩

theorem mul (hn : Norm n) (hm : Norm m) : Norm (n*m) := by
  obtain ⟨x,y,hx⟩ := hn
  obtain ⟨u,v,hu⟩ := hm
  exact ⟨x*u-3*y*v,x*v+y*u,by rw [Nat.cast_mul,←hx,←hu];ring⟩

theorem confined (h : Confined3 n) : Norm n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n=0
    · exact ⟨0,0,by simp [h0]⟩
    by_cases h1 : n=1
    · exact ⟨1,0,by simp [h1]⟩
    obtain ⟨q,hq,m,he⟩ := Nat.exists_prime_and_dvd h1
    have hlt : m<n := by
      have := hq.two_le
      have hm : 0 < m := by by_contra! hh; simp [show m=0 by omega] at he; contradiction
      nlinarith
    have hn : Norm m := ih m hlt (fun d hd => h d (hd.trans ⟨q,by rw [he,mul_comm]⟩))
    rw [he]
    exact mul (prime hq (h q ⟨m,he⟩)) hn

/-- Coordinates can be signed. The two cross-products differ by two. -/
def Frame (p : ℕ) : Prop := ∃ r l k w : ℤ,
  r*l-3*k*w=2 ∧ r^2+l^2+3*(k^2+w^2)=3*(p:ℤ)+5 ∧
  r%2=1 ∧ l%2=1 ∧ k%2=1 ∧ w%2=1

private theorem parity (x : ℤ) : x^2%4=x%2 := by
  rw [pow_two,Int.mul_emod]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with h|h|h|h <;> rw [h] <;> omega

theorem frame (hm : p%24=1) (hx : Confined3 ((p+3)/4))
    (hk : Confined3 ((3*p+1)/4)) : Frame p := by
  obtain ⟨x,y,hx⟩ := confined hx
  obtain ⟨u,v,hu⟩ := confined hk
  have h1 : 4*(x^2+3*y^2)=(p:ℤ)+3 := by omega
  have h2 : 4*(u^2+3*v^2)=3*(p:ℤ)+1 := by omega
  have hs : x%2+y%2=1 ∧ x%2=u%2 ∧ y%2=v%2 := by
    have := parity x
    have := parity y
    have := parity u
    have := parity v
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;>
      rcases (show u%2=0 ∨ u%2=1 by omega) with g|g <;> omega
  refine ⟨3*y-u,3*y+u,v-x,v+x,?_,?_,by omega,by omega,by omega,by omega⟩ <;>
    nlinarith only [h1,h2]

/-- Split the half-row scale into two positive parts for which adding
twelve times their product to p gives an exact square. -/
def Split (p : ℕ) : Prop := ∃ i j c : ℕ, 0 < i ∧ i ≤ j ∧
    p=4*(i+j)+1 ∧ c^2=p+12*i*j

theorem split (hp : p.Prime) (hm : p%24=1) (hx : Confined3 ((p+3)/4))
    (hk : Confined3 ((3*p+1)/4)) : Split p := by
  let M := p/4
  have hM : p=4*M+1 := by unfold M; omega
  obtain ⟨x,y,h⟩ := mul (confined hx) (confined hk)
  let c := x.natAbs
  let d := y.natAbs
  have hprod : c^2+3*d^2=(M+1)*(3*M+1) := by
    rw [show (p+3)/4=M+1 by omega, show (3*p+1)/4=3*M+1 by omega] at h
    unfold c d
    zify
    simpa only [sq_abs,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  have hd : d ≤ M := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left (show M+1 ≤ d by omega) 2]
  have hlt : d<M := by
    apply lt_of_le_of_ne hd
    intro he
    have hsq : p=c*c := by rw [he] at hprod; nlinarith
    have hdiv := hp.eq_one_or_self_of_dvd c ⟨c,hsq⟩
    have := hp.two_le
    rcases hdiv with hh|hh <;> nlinarith
  have he : d%2=0 := by
    have h4 : (M+1)*(3*M+1)%4=1 := by
      rw [Nat.mul_mod]
      rcases (show M%4=0 ∨ M%4=2 by omega) with h0|h0 <;>
        rw [show (M+1)%4=M%4+1 by omega,show (3*M+1)%4=M%4+1 by omega,h0]
    rw [←hprod,Nat.add_mod,Nat.pow_mod,Nat.mul_mod,Nat.pow_mod d] at h4
    by_contra! hh
    rcases (show d%4=1 ∨ d%4=3 by omega) with h1|h1 <;>
      rcases (show c%4=0 ∨ c%4=1 ∨ c%4=2 ∨ c%4=3 by omega) with h2|h2|h2|h2 <;>
      rw [h1,h2] at h4 <;> contradiction
  let i := (M-d)/2
  let j := (M+d)/2
  have hi : M=i+j := by unfold i j; omega
  have hj : j=i+d := by unfold i j; omega
  refine ⟨i,j,c,by omega,by omega,by omega,?_⟩
  rw [hM,hi,hj]
  rw [hi,hj] at hprod
  nlinarith only [hprod]

theorem conjecture_iff : Conjecture ↔
    ∀ p : ℕ, p.Prime → ThirdResidual p → ¬ QuickII (p/4) →
      ¬ ScaledFrame.At p 3 2 → Confined3 ((3*p+1)/4) → Frame p → Split p →
      ∃ L : ℕ, MixedFrame.At p L := by
  constructor
  · intro h p hp hr hn _ _ _ _
    exact MixedFrame.of_tight (conjecture_iff_remaining.mp h p hp hr hn)
  · intro h
    apply MixedFrame.conjecture_iff.mpr
    intro p hp hr hn _ hsmall
    have hm : p%24=1 := by have := hr.1.1; simp [Mordell] at this; omega
    by_cases hit : ScaledFrame.At p 3 2
    · have he := ScaledFrame.solve hp.pos hit
      have ht := (quick_or_tight (M:=p/4) (by rwa [show 4*(p/4)+1=p by omega]) (by omega))
      rw [show 4*(p/4)+1=p by omega] at ht
      obtain ⟨L,hL⟩ := MixedFrame.of_tight ((ht.mp he).resolve_left hn)
      exact ⟨L,lt_of_not_ge (fun hl => hsmall L hl hL),hL⟩
    have hx : Confined3 ((p+3)/4) := fun d hd =>
      hr.1.2.1 d (hd.trans (Nat.dvd_mul_left ..))
    have hk := ScaledFrame.first hm hit
    obtain ⟨L,hL⟩ := h p hp hr hn hit hk (frame hm hx hk) (split hp hm hx hk)
    exact ⟨L,lt_of_not_ge (fun hl => hsmall L hl hL),hL⟩


/-- No product of primes from the two parts or their sum can supply
the required common factor of a Type I solution. -/
theorem outside {i j c s a d e : ℕ} (hm : p%24=1) (sum : p=4*(i+j)+1)
    (balance : c^2=p+12*i*j) (hd : 0 < d) (row : 4*d ∣ s+p)
    (prod : s*e=4*a^2*d+1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ J(q | p) = -1 ∧ ¬q ∣ 12*i*j*(i+j) := by
  obtain ⟨q,hq,hdiv,hneg⟩ := GlobalII.negative_prime hd
    (typeI_sign (by omega : p%4=1) hd row prod)
  refine ⟨q,hq,hdiv,hneg,?_⟩
  intro bad
  rcases hq.eq_two_or_odd' with h2|ho
  · rw [h2,Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_eq_if_mod_eight] at hneg
    split_ifs at hneg; omega
  have hj := jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p%4=1) ho
  rw [hneg] at hj
  have he : ∃ u : ℕ, p ≡ u^2 [MOD q] := by
    rcases hq.dvd_mul.mp bad with h|h
    · exact ⟨c,by rw [balance];simpa using
        (Nat.modEq_zero_iff_dvd.mpr h).symm.add_left p⟩
    · exact ⟨1,by rw [sum];simpa using
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h 4)).add_right 1⟩
  obtain ⟨u,hu⟩ := he
  rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hu),Nat.cast_pow,jacobiSym.pow_left] at hj
  nlinarith

end ESC.PairedNorm
