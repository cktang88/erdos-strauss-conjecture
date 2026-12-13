module

public import ESC.Hinge
public import ESC.UniqueMark

@[expose] public section

/-! Exact residual problem after the direct transfer and the signed divisor test. -/
namespace ESC.ResidualMark

open scoped NumberTheorySymbols
open Origins Exchange

variable {M j ρ p : ℕ}

def Signed (p : ℕ) : Prop :=
  ∃ m A : ℕ, m%4=3 ∧ A ∣ p*m+1 ∧ m ∣ A+2 ∧ J(A | p) = -1

theorem Signed.sol (hp : p.Prime) (h8 : p%8=1) (h : Signed p) : Sol p := by
  obtain ⟨m,A,hm,ha,hs,hj⟩ := h
  exact Hinge.solve ((Hinge.exact h8 hm).mpr ⟨A,ha,hs,hj⟩) hp

/-- The factor a is the denominator of X/ρ in lowest terms. -/
theorem factor (hj : 0 < j) (h : Marked M j ρ) :
    ∃ a d u : ℕ, 0 < a ∧ 0 < d ∧ 0 < u ∧ a.Coprime u ∧
      ρ=a^2*d ∧ M+j=u*a*d := by
  obtain ⟨g,u,a,hg,hc,hx,hr⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left ρ (show 0 < M+j by omega))
  have had : a ∣ g := by
    apply (hc.symm.pow_right 2).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right hg
    rw [← hr,show u^2*g*g=(M+j)^2 by rw [hx];ring]
    exact h.1
  obtain ⟨d,hd⟩ := had
  have hgd : 0 < a*d := by omega
  exact ⟨a,d,u,Nat.pos_of_mul_pos_right hgd,Nat.pos_of_mul_pos_left hgd,
    Nat.pos_of_mul_pos_right (show 0 < u*g by omega),hc.symm,
    by rw [hr,hd];ring,by rw [hx,hd];ring⟩

/-- The complementary index m supplies the opposite pair even for a composite input. -/
theorem decode {a d u : ℕ} (hj : 0 < j) (h : Marked M j ρ)
    (hr : ρ=a^2*d) (hx : M+j=u*a*d) :
    ∃ m v, m%4=3 ∧ (4*j-1)*m=4*ρ+1 ∧
      (4*M+1)*m+1=4*d*v*a ∧ a+v=u*m := by
  obtain ⟨m,hm⟩ := h.product hj
  have hs : 4*j-1+1=4*j := by omega
  have h4 : m%4=3 := by
    have hz := congrArg (· % 4) hm
    rw [Nat.mul_mod (4*j-1),show (4*j-1)%4=3 by omega] at hz
    omega
  have he : (4*M+1)*m+1+4*d*a*a=4*d*a*(u*m) := by
    linear_combination hm + m*hs + 4*m*hx - 4*hr
  have hv : a < u*m := by
    by_contra! h'
    have := Nat.mul_le_mul_left (4*d*a) h'
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hv.le
  refine ⟨m,v,h4,hm.symm,?_,hv.symm⟩
  linear_combination he + 4*d*a*hv

/-- A mark dividing twice the linear row forces the signed test. -/
theorem thin (h8 : (4*M+1)%8=1) (hj : 0 < j) (h : Marked M j ρ)
    (ht : ρ ∣ 2*(M+j)) : Signed (4*M+1) := by
  obtain ⟨a,d,u,ha,hd,_,hc,hr,hx⟩ := factor hj h
  have ha2 : a ∣ 2 := by
    apply hc.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0 < a*d)
    rwa [show a*(a*d)=ρ by rw [hr];ring,
      show 2*u*(a*d)=2*(M+j) by rw [hx];ring]
  obtain ⟨m,v,hm,_,he,hv⟩ := decode hj h hr hx
  have hsmall : Hinge.Small (4*M+1) m := by
    have := Nat.le_of_dvd (by decide) ha2
    exact ⟨v,d,a,he,⟨u,by rw [add_comm,hv,mul_comm]⟩,by omega⟩
  obtain ⟨A,hA⟩ := (Hinge.exact h8 hm).mp hsmall
  exact ⟨m,A,hm,hA⟩

/-- The sign belongs to the divisor itself and survives taking the least target. -/
theorem signs (hp : (4*M+1).Prime) (hj : 0 < j) (hjM : j ≤ M)
    (h : Marked M j ρ) : J(ρ | 4*M+1) = -1 ∧ J(leastTarget M ρ | 4*M+1) = -1 := by
  obtain ⟨a,d,u,ha,hd,hu,_,hr,hx⟩ := factor hj h
  obtain ⟨m,_,_,he,_,_⟩ := decode hj h hr hx
  have hs : 4*j-1+(4*M+1) = 4*u*a*d := by rw [show 4*u*a*d=4*(M+j) by rw [hx];ring];omega
  have hneg := typeI_sign (by omega : (4*M+1)%4=1) hd
    (show 4*d ∣ 4*j-1+(4*M+1) from ⟨u*a,by rw [hs];ring⟩)
    (a:=a) (e:=m) (by rw [he,hr];ring)
  have hc := Nat.coprime_of_lt_prime (by omega : M+j ≠ 0) (by omega) hp
  have hc' : a.Coprime (4*M+1) := hc.symm.of_dvd_left ⟨u*d,by rw [hx];ring⟩
  have hn : J(ρ | 4*M+1) = -1 := by
    have hh : (a:ℤ).gcd (↑(4*M+1:ℕ)) = 1 := by rw [Int.gcd_natCast_natCast];exact hc'
    rw [hr,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.sq_one' hh,one_mul,hneg]
  refine ⟨hn,?_⟩
  let g := ρ.gcd (M^2)
  have ht : g*leastTarget M ρ=ρ := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have pos (x : ℕ) (hdv : x ∣ M) : J(x | 4*M+1) = 1 := by
    have he : 4*M+1 ≡ 1 [MOD 4*x] := by
      apply Nat.ModEq.add_right 1 ((Nat.modEq_zero_iff_dvd.mpr
        (Nat.mul_dvd_mul_left 4 hdv)))
    rw [jacobiSym.mod_right' x (Nat.odd_iff.mpr (by omega)),
      show (4*M+1)%(4*x)=1%(4*x) from he,
      ← jacobiSym.mod_right' x (Nat.odd_iff.mpr (by decide : 1%2=1)),jacobiSym.one_right]
  obtain ⟨b,c,hb,hc,hh⟩ := Nat.dvd_mul.mp
    (show g ∣ M*M by rw [← sq];exact Nat.gcd_dvd_right ..)
  have hg : J(g | 4*M+1) = 1 := by
    rw [← hh,Nat.cast_mul,jacobiSym.mul_left,pos b hb,pos c hc,one_mul]
  rw [← ht,Nat.cast_mul,jacobiSym.mul_left,hg,one_mul] at hn
  exact hn

def Row (M ρ j : ℕ) : Prop :=
  0 < j ∧ j ≤ M ∧ ρ ∣ (M+j)^2 ∧ ¬ρ ∣ 2*(M+j) ∧ 4*j-1 ∣ 4*ρ+1

theorem Row.marked (h : Row M ρ j) : Marked M j ρ := by
  obtain ⟨hj,_,hd,_,hs⟩ := h
  have hc : (4*j-1).Coprime 4 :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*j)).mpr
      (Nat.coprime_one_left _)).of_dvd_right (Nat.dvd_mul_right ..)
  refine ⟨hd,hc.dvd_of_dvd_mul_left ?_⟩
  rw [show 4*(j+ρ)=4*j-1+(4*ρ+1) by omega]
  exact dvd_add dvd_rfl hs

/-- A single existence obligation. All the extra properties in the forward
direction are forced by an arbitrary solution under the two exclusions. -/
def Need (M : ℕ) : Prop :=
  ∃ ρ : ℕ, J(leastTarget M ρ | 4*M+1) = -1 ∧ ∃! j, Row M ρ j

theorem Need.sol (h : Need M) : Sol (4*M+1) := by
  obtain ⟨ρ,_,j,hr,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,H,_⟩ := hr.marked.attain hr.1 hr.2.1
  exact H.solve

theorem of_via (hp : (4*M+1).Prime) (h8 : (4*M+1)%8=1)
    (hn : ¬ Signed (4*M+1)) (hv : Via (4*M+1)) : Need M := by
  obtain ⟨L,A,n,D,w,u,v,r⟩ := hv
  let j := n*D*u
  let ρ := n*D*n*(L*A)
  have hj : 0 < j := Nat.mul_pos (Nat.mul_pos r.first r.coeff) r.left
  have hjM : j ≤ M := by
    have := r.short
    rw [show 4*n*D*u=4*j by unfold j;ring] at this
    omega
  have hh : ViaAt M j ρ (L*A) := ⟨L,A,n,D,w,u,v,r,rfl,rfl,rfl⟩
  have h := hh.spec.1
  refine ⟨ρ,(signs hp hj hjM h).2,j,
    ⟨hj,hjM,h.1,fun ht => hn (thin h8 hj h ht),h.product hj⟩,?_⟩
  intro k hk
  exact hk.marked.unique h hk.1 hj

theorem exact (hp : (4*M+1).Prime) (hm : Mordell (4*M+1)) :
    Sol (4*M+1) ↔ Incoming (4*M+1) ∨ Signed (4*M+1) ∨ Need M := by
  have h8 : (4*M+1)%8=1 := by simp [Mordell] at hm;omega
  have h12 : (4*M+1)%12=1 := by simp [Mordell] at hm;omega
  constructor
  · intro hs
    rcases (Exchange.exact hp h12).mp hs with hi|hv
    · exact .inl hi
    exact .inr (or_iff_not_imp_left.mpr fun hn => of_via hp h8 hn hv)
  · rintro (hi|hs|hr)
    · exact (Exchange.exact hp h12).mpr (.inl hi)
    · exact hs.sol hp h8
    · exact hr.sol

/-- This is an equivalence. The universal statement on the right is open. -/
theorem conjecture_iff :
    Conjecture ↔ ∀ M : ℕ, (4*M+1).Prime → Mordell (4*M+1) →
      ¬ Incoming (4*M+1) → ¬ Signed (4*M+1) → Need M := by
  rw [conjecture_iff_primes]
  constructor
  · intro h M hp hm hi hs
    exact (((exact hp hm).mp (h _ hp)).resolve_left hi).resolve_left hs
  · intro h p hp
    by_cases hm : Mordell p
    · obtain ⟨M,rfl⟩ : ∃ M, p=4*M+1 := ⟨p/4, by simp [Mordell] at hm;omega⟩
      rw [exact hp hm,or_iff_not_imp_left,or_iff_not_imp_left]
      exact h M hp hm
    exact sol_of_not_mordell hp hm

end ESC.ResidualMark
