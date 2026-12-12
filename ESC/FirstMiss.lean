module

public import ESC.FirstPair
public import ESC.ElevenExamples

@[expose] public section

namespace ESC.FirstPair

/-- The least product not dividing M can itself be prime and still fail,
even after the first five offsets have all been excluded. -/
theorem miss_131041 :
    MissesFive 131041 ∧ FourthResidual 131041 ∧
    (∀ m, 0 < m → m < 11 → m ∣ 131041/4) ∧ ¬ 11 ∣ 131041/4 ∧
    (∀ u a s : ℕ, u*a = 11 → s ∣ a*131041+u → ¬ 44 ∣ s+131041) ∧
    ShortPair 131041 ∧ QuickII (131041/4) := by
  have hp : Nat.Prime 131041 := by norm_num
  have miss : MissesFive 131041 := by
    refine ⟨hp,?_⟩
    rintro t ht ht' ⟨x,y,z,he,hx,hy,hz,eq⟩
    obtain ⟨c,hd,hc⟩ := (completes_iff_branch hp (by decide)
      (show 131041 < 4*x by omega) (by omega)).mp ⟨y,z,hy,hz,eq⟩
    have test (L : List ℕ) (hpr : ∀ q ∈ L, Nat.Prime q) (hprod : x = L.prod)
        (hr : rejects (4*L.prod-131041) L.prod L 1 = true) : False := by
      subst x
      have h := rejects_sound hpr hd hr
      rw [one_mul] at h
      exact h hc
    have lo : 32761 ≤ x := by omega
    have hi : x ≤ 32765 := by omega
    interval_cases x
    · exact test [181,181] (by norm_num) (by decide) (by decide +kernel)
    · exact test [2,16381] (by norm_num) (by decide) (by decide +kernel)
    · exact test [3,67,163] (by norm_num) (by decide) (by decide +kernel)
    · exact test [2,2,8191] (by norm_num) (by decide) (by decide +kernel)
    · exact test [5,6553] (by norm_num) (by decide) (by decide +kernel)
  refine ⟨miss, (fourthResidual_iff_no_small_offset (by decide : 0 < 131041)).mpr
    (fun t ht ht' => miss.2 t ht (by omega)), ?_, by decide, ?_,
    ⟨1,44,255,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩, ⟨6,by decide,by decide,9,Or.inr ?_⟩⟩
  · intro m hm hb
    interval_cases m <;> decide
  · intro u a s he hs
    have hu := (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp (show u ∣ 11 from ⟨a,he.symm⟩)
    rcases hu with rfl|rfl
    · obtain rfl : a = 11 := by omega
      rw [show 11*131041+1 = 2*(2*(3*120121)) by decide] at hs
      obtain ⟨b,k,hb,hk,rfl⟩ := Nat.dvd_mul.mp hs
      obtain ⟨c,j,hc,hj,rfl⟩ := Nat.dvd_mul.mp hk
      obtain ⟨d,e,hd,he',rfl⟩ := Nat.dvd_mul.mp hj
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hb with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hc with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 120121)).mp he' with rfl|rfl <;> decide
    · obtain rfl : a = 1 := by omega
      rw [show 1*131041+11 = 2*(2*(3*(67*163))) by decide] at hs
      obtain ⟨b,k,hb,hk,rfl⟩ := Nat.dvd_mul.mp hs
      obtain ⟨c,j,hc,hj,rfl⟩ := Nat.dvd_mul.mp hk
      obtain ⟨d,i,hd,hi,rfl⟩ := Nat.dvd_mul.mp hj
      obtain ⟨e,f,he',hf,rfl⟩ := Nat.dvd_mul.mp hi
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hb with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hc with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 67)).mp he' with rfl|rfl <;>
        rcases (Nat.dvd_prime (by norm_num : Nat.Prime 163)).mp hf with rfl|rfl <;> decide
  · unfold Transfer.FixedAt
    decide

/-- The same initial congruences and offset exclusions, with the opposite answer at product 11. -/
theorem hit_241921 :
    MissesFive 241921 ∧ FourthResidual 241921 ∧
    (∀ m, 0 < m → m ≤ 11 → 241921 ≡ 131041 [MOD 4*m]) ∧
    (∀ m, 0 < m → m < 11 → m ∣ 241921/4) ∧ ¬ 11 ∣ 241921/4 ∧
    211 ∣ 11*241921+1 ∧ 44 ∣ 211+241921 ∧
    (¬ ∃ z, z ∣ 11*241921+1 ∧ 44 ∣ z+1) ∧
    ShortPair 241921 ∧ QuickII (241921/4) := by
  have hp : Nat.Prime 241921 := by norm_num
  have miss : MissesFive 241921 := by
    refine ⟨hp,?_⟩
    rintro t ht ht' ⟨x,y,z,he,hx,hy,hz,eq⟩
    obtain ⟨c,hd,hc⟩ := (completes_iff_branch hp (by decide)
      (show 241921 < 4*x by omega) (by omega)).mp ⟨y,z,hy,hz,eq⟩
    have test (L : List ℕ) (hpr : ∀ q ∈ L, Nat.Prime q) (hprod : x = L.prod)
        (hr : rejects (4*L.prod-241921) L.prod L 1 = true) : False := by
      subst x
      have h := rejects_sound hpr hd hr
      rw [one_mul] at h
      exact h hc
    have lo : 60481 ≤ x := by omega
    have hi : x ≤ 60485 := by omega
    interval_cases x
    · exact test [31,1951] (by norm_num) (by decide) (by decide +kernel)
    · exact test [2,30241] (by norm_num) (by decide) (by decide +kernel)
    · exact test [3,20161] (by norm_num) (by decide) (by decide +kernel)
    · exact test [2,2,15121] (by norm_num) (by decide) (by decide +kernel)
    · exact test [5,12097] (by norm_num) (by decide) (by decide +kernel)
  refine ⟨miss, (fourthResidual_iff_no_small_offset (by decide : 0 < 241921)).mpr
    (fun t ht ht' => miss.2 t ht (by omega)), ?_, ?_, by decide, by decide, by decide, ?_,
    ⟨1,11,211,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide⟩, ⟨6,by decide,by decide,4,Or.inr ?_⟩⟩
  · intro m hm hb
    interval_cases m <;> decide
  · intro m hm hb
    interval_cases m <;> decide
  · rintro ⟨z,hz,h⟩
    rw [show 11*241921+1 = 2*(2*(3*(211*1051))) by decide] at hz
    obtain ⟨b,k,hb,hk,rfl⟩ := Nat.dvd_mul.mp hz
    obtain ⟨c,j,hc,hj,rfl⟩ := Nat.dvd_mul.mp hk
    obtain ⟨d,i,hd,hi,rfl⟩ := Nat.dvd_mul.mp hj
    obtain ⟨e,f,he,hf,rfl⟩ := Nat.dvd_mul.mp hi
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hb with rfl|rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hc with rfl|rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with rfl|rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 211)).mp he with rfl|rfl <;>
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1051)).mp hf with rfl|rfl <;> revert h <;> decide
  · unfold Transfer.FixedAt
    decide

end ESC.FirstPair
