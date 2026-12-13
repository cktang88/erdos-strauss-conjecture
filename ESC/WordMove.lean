module

public import ESC.Exchange

@[expose] public section

/-! Force a minus word [s,t,4q] by subproducts at q = 11. -/
namespace ESC.WordMove

variable {p q f s t : ℕ}

/-- The terminal digit 4q gives a one-copy direct mark with r = 1.
We include the boundary case t = 1. -/
theorem row (hp : 4*q < p) (hq : 0 < q) (ht : 0 < t)
    (he : p+4*q=s*f) (hf : f+1=4*q*t) :
    (∃ W, p+s=4*q*W ∧ 1 ∣ W^2 ∧ 0<s ∧ s<p ∧ s ∣ 4*q*1+p) ∧ Sol p := by
  have hs := Nat.pos_of_mul_pos_right (show 0 < s*f by omega)
  have hf3 : 3 ≤ f := by nlinarith
  have hsp : s<p := by nlinarith
  have hm : 4*q*(s*t)=p+s+4*q := by linarith only [he,congrArg (s * ·) hf]
  obtain ⟨W,hW⟩ := Nat.exists_eq_succ_of_ne_zero (show s*t≠0 by positivity)
  have hw : p+s=4*q*W := by rw [hW,Nat.mul_succ] at hm;omega
  have hw0 : 0<W := Nat.pos_of_mul_pos_left (show 0<4*q*W by omega)
  have hp0 : 0 < p := by omega
  refine ⟨⟨W,hw,one_dvd _,hs,hsp,⟨f,by omega⟩⟩,?_⟩
  refine ⟨q*W,p*q*t,p*q*t*W,by positivity,by positivity,by positivity,?_⟩
  unfold Eqn
  have e : 4*q*W*t = p*t+W+1 := by linarith only [congrArg (· * t) hw, hW]
  linarith only [congrArg (· * (p^2*q^2*t*W)) e]

def allowed13 : List ℕ := [1,3,7,9,13,17,19,21,23,27,37,39]
def allowed17 : List ℕ := [1,3,5,7,13,15,17,19,21,25,31,39]

def safe (a : ℕ) : Prop := a ≠ 35 ∧ a ≠ 43 ∧ a ≠ 29 ∧ a ≠ 41

instance (a : ℕ) : Decidable (safe a) := by unfold safe; infer_instance

set_option maxHeartbeats 1200000 in
private theorem table : ∀ x y : Fin 44, safe x.val → safe y.val →
    ((15*x.val*y.val)%44=13 → x.val ∈ allowed13) ∧
    ((15*x.val*y.val)%44=17 → x.val ∈ allowed17) := by decide +kernel

def erase (r : ℕ) (S : List ℕ) := S.filter fun x => r*x%44 ∈ S

def dead : ℕ → List ℕ → Bool
  | 0, _ => false
  | n+1, S => S.all fun r => r%11 == 1 || r%11 == 10 || dead n (erase r S)

set_option maxHeartbeats 4000000 in
private theorem seven : dead 7 allowed13 = true ∧ dead 7 allowed17 = true := by decide +kernel

private theorem length_bound {xs S : List ℕ} {n : ℕ} (hd : dead n S = true)
    (hx : ∀ r ∈ xs, r%11 ≠ 1 ∧ r%11 ≠ 10)
    (ha : ∀ d, d ∣ xs.prod → d%44 ∈ S) : xs.length < n := by
  induction n generalizing S xs with
  | zero => simp [dead] at hd
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons r rs =>
      have hr := hx r (by simp)
      have hm := ha r (by simp)
      have ht : dead n (erase (r%44) S) = true := by
        have := List.all_eq_true.mp hd (r%44) hm
        simpa [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 44),hr.1,hr.2] using this
      simp only [List.length_cons,Nat.succ_lt_succ_iff]
      apply ih ht (fun x h => hx x (by simp [h]))
      intro d h
      have h1 := ha d (dvd_mul_of_dvd_right h r)
      have h2 := ha (r*d) (Nat.mul_dvd_mul_left r h)
      simp only [erase,List.mem_filter,decide_eq_true_eq,Nat.mod_mul_mod,Nat.mul_mod_mod]
      exact ⟨h1,h2⟩


theorem supply {xs : List ℕ} (hp : p%44 = 13 ∨ p%44 = 17)
    (hf : p+44 = 15*f) (hprod : xs.prod ∣ f) (hl : 7 ≤ xs.length)
    (hx : ∀ r ∈ xs, r%11 ≠ 1 ∧ r%11 ≠ 10) :
    ∃ D, D ∣ p+44 ∧ D%44=43 := by
  by_contra! h
  have hu (d : ℕ) (hd : d ∣ f) : safe (d%44) := by
    have hz (t : ℕ) (ht : t ∣ 15) : (t*d)%44 ≠ 43 := h _ (by rw [hf];exact mul_dvd_mul ht hd)
    have h1 := hz 1 (by decide)
    have h3 := hz 3 (by decide)
    have h5 := hz 5 (by decide)
    have h15 := hz 15 (by decide)
    unfold safe
    omega
  have hi (d : ℕ) (hd : d ∣ xs.prod) :
      (p%44 = 13 → d%44 ∈ allowed13) ∧ (p%44 = 17 → d%44 ∈ allowed17) := by
    obtain ⟨e,he⟩ := hd.trans hprod
    have ht := table ⟨d%44, Nat.mod_lt _ (by decide)⟩ ⟨e%44,Nat.mod_lt _ (by decide)⟩
      (hu d (hd.trans hprod)) (hu e ⟨d,by rw [he,mul_comm]⟩)
    have h0 : (15*(d%44)*(e%44))%44 = p%44 := by
      rw [Nat.mul_mod_mod, mul_assoc,mul_left_comm,Nat.mod_mul_mod,mul_left_comm, ← he, ← hf]
      simp
    exact ⟨fun h => ht.1 (h0.trans h),fun h => ht.2 (h0.trans h)⟩
  rcases hp with h13|h17
  · exact (Nat.not_lt.mpr hl) (length_bound seven.1 hx fun _ hd => (hi _ hd).1 h13)
  · exact (Nat.not_lt.mpr hl) (length_bound seven.2 hx fun _ hd => (hi _ hd).2 h17)

theorem force {xs : List ℕ} (hp : p%44 = 13 ∨ p%44 = 17) (hb : 44 < p)
    (hf : p+44 = 15*f) (hprod : xs.prod ∣ f) (hl : 7 ≤ xs.length)
    (hx : ∀ r ∈ xs, r%11 ≠ 1 ∧ r%11 ≠ 10) :
    (∃ W s, p+s=4*11*W ∧ 1 ∣ W^2 ∧ 0<s ∧ s<p ∧ s ∣ 4*11*1+p) ∧ Sol p := by
  obtain ⟨D,⟨s,he⟩,hd⟩ := supply hp hf hprod hl hx
  obtain ⟨⟨W,hW⟩,hp⟩ := row (q:=11) (t:=D/44+1) hb (by decide) (by omega) (he.trans (mul_comm _ _)) (by omega)
  exact ⟨⟨W,s,hW⟩,hp⟩

end ESC.WordMove
