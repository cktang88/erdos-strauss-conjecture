module

public import ESC.FirstExchange
public import ESC.Transport

@[expose] public section

/-! What a Type I solution must use if a(u+a) divides the quarter index. -/

namespace ESC.Split

variable {p u a s k : ℕ}

private theorem factor (h : p = 1+4*a*(u+a)*k) :
    a*p+u = (u+a)*(1+4*a^2*k) ∧ p = 1+4*a^2*k + 4*u*a*k := by
  rw [h]; constructor <;> ring

/-- Factoring first gives a test in two smaller divisor sets. -/
theorem pair_iff (hp : p.Prime) (hs : 0 < s) (hl : s < p)
    (h : p = 1+4*a*(u+a)*k) :
    (s ∣ a*p+u ∧ 4*u*a ∣ s+p) ↔
      ∃ e t y, e ∣ u+a ∧ t*y = 1+4*a^2*k ∧ s = e*t ∧ 4*u*a ∣ e+y := by
  obtain ⟨hF,hT⟩ := factor h
  have eq (e t y : ℕ) (ht : t*y = 1+4*a^2*k) :
      e*t+p = t*(e+y)+4*u*a*k := by linarith
  constructor
  · rintro ⟨hd,hm⟩
    rw [hF] at hd
    obtain ⟨e,t,he,⟨y,hy⟩,hst⟩ := Nat.dvd_mul.mp hd
    have cop := Nat.coprime_of_lt_prime hs.ne' hl hp
    have hc := (Nat.coprime_self_add_left.mpr cop).symm.of_dvd_right hm
    have ht := hc.of_dvd_left (show t ∣ s by rw [← hst]; exact Nat.dvd_mul_left _ _)
    refine ⟨e,t,y,he,hy.symm,hst.symm,ht.symm.dvd_of_dvd_mul_left ?_⟩
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (4*u*a) k)).mpr
    rwa [← eq e t y hy.symm,hst]
  · rintro ⟨e,t,y,he,ht,rfl,hd⟩
    rw [hF,← ht,eq e t y ht]
    exact ⟨Nat.mul_dvd_mul he (Nat.dvd_mul_right _ _),
      Nat.dvd_add (dvd_mul_of_dvd_right hd _) (Nat.dvd_mul_right _ _)⟩

/-- In the absence of Type II, both factors of s must be nontrivial.
Moreover T = 1+4a²k must have a proper divisor at least 4ua-(u+a). -/
theorem necessary (hp : p.Prime) (hr : ThirdResidual p) (hn : ¬ QuickII (p/4))
    (hu : 0 < u) (ha : 0 < a) (hs : 0 < s) (hl : s < p)
    (h : p = 1+4*a*(u+a)*k) (hd : s ∣ a*p+u) (hm : 4*u*a ∣ s+p) :
    ∃ e t y, e ∣ u+a ∧ t*y = 1+4*a^2*k ∧ s = e*t ∧ 4*u*a ∣ e+y ∧
      1 < e ∧ 1 < t ∧ 1 < y ∧ 4*u*a ≤ u+a+y := by
  obtain ⟨e,t,y,he,ht,hst,hdv⟩ := (pair_iff hp hs hl h).mp ⟨hd,hm⟩
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (by omega)
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (show 0 < e*t by omega)
  have hy0 : 0 < y := Nat.pos_of_mul_pos_left (show 0 < t*y by omega)
  have heb := Nat.le_of_dvd (by omega : 0 < u+a) he
  have hb := Nat.le_of_dvd (by omega : 0 < e+y) hdv
  have hy1 : 1 < y := by nlinarith [Nat.le_mul_of_pos_left a hu, Nat.le_mul_of_pos_right u ha]
  refine ⟨e,t,y,he,ht,hst,hdv,?_,?_,hy1,by omega⟩
  · by_contra! hle
    obtain rfl : e = 1 := by omega
    have h4 := hr.1.1
    simp [Mordell] at h4
    have eq : 4*(p/4)+1 = p := by omega
    have hyy : y ∣ a*p+u := by
      rw [(factor h).1,← ht]
      exact dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _
    rw [add_comm] at hdv
    exact hn (Linear.quick_of_divisor (M := p/4) (by rwa [eq]) (by omega) hu ha
      (by rwa [eq]) hdv)
  · by_contra! hle
    have heq : s = e := by rw [hst,show t = 1 by omega,mul_one]
    obtain ⟨d,hdd⟩ := hm
    exact hn (Transport.opposite (u:=1) (a:=1) (r:=u) (t:=a) (b:=1) (c:=1) (d:=d)
      hp hr hs hl (by simpa using hdd) (by simpa [heq] using he))

/-- Start with divisors of the two known factors. No primality, size bound
or prior solution is needed to produce the three denominators. -/
theorem sufficient {e y : ℕ} (hu : 0 < u) (ha : 0 < a)
    (h : p = 1+4*a*(u+a)*k) (he : e ∣ u+a) (hy : y ∣ 1+4*a^2*k)
    (hd : 4*u*a ∣ e+y) : Sol p := by
  obtain ⟨t,ht⟩ := hy
  have hp : 0 < p := by omega
  apply sol_of_sieve_divisor (s := e*t) hp hu ha (dvd_refl p)
  · rw [(factor h).1,ht]
    exact Nat.mul_dvd_mul he (Nat.dvd_mul_left _ _)
  · rw [show e*t+p = t*(e+y)+4*u*a*k by linarith only [(factor h).2,ht]]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hd _) (Nat.dvd_mul_right _ _)

/-- A nontrivial split at p=9601. Its Type II hit lies elsewhere. -/
theorem split_9601 :
    9601 = 1+4*1*(9+1)*240 ∧ 5 ∣ 9+1 ∧ 31 ∣ 1+4*1^2*240 ∧ 4*9*1 ∣ 5+31 ∧
    Sol 9601 ∧ ¬ ∃ z, z ∣ 9601+9 ∧ 36 ∣ z+1 := by
  refine ⟨by decide,by decide,by decide,by decide,
    sufficient (u:=9) (a:=1) (k:=240) (e:=5) (y:=31) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),?_⟩
  rintro ⟨z,hz,h⟩
  rw [show 9601+9 = 2*(5*(31*31)) by decide] at hz
  obtain ⟨b,i,hb,hi,rfl⟩ := Nat.dvd_mul.mp hz
  obtain ⟨c,j,hc,hj,rfl⟩ := Nat.dvd_mul.mp hi
  obtain ⟨d,f,hd,hf,rfl⟩ := Nat.dvd_mul.mp hj
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hb with rfl|rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hc with rfl|rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp hd with rfl|rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 31)).mp hf with rfl|rfl <;> revert h <;> decide

end ESC.Split
