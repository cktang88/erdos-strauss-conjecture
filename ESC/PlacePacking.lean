module

public import ESC.Numerator
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Distinct failed diagonals use distinct primes. See research/ComponentsTensor.md. -/
namespace ESC.PlacePacking
variable {ι : Type} {p v m : ℕ} {W : ι → ℕ} {S : Finset ι}

theorem count (hm : 0 < m) (hw : ∀ i ∈ S, 0 < W i)
    (cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → m ∣ W i * W j) :
    (S.filter (fun i => ¬ m ∣ (W i)^2)).card ≤ m.primeFactors.card := by
  classical
  let B := S.filter (fun i => ¬ m ∣ (W i)^2)
  have sub {i : ι} (hi : i ∈ B) : i ∈ S := (Finset.mem_filter.mp hi).1
  -- Charge each failure to one deficient prime.
  have bad : ∀ i : ↥B, ∃ l : ↥m.primeFactors,
      2 * (W i).factorization l < m.factorization l := by
    intro i
    have h := (Finset.mem_filter.mp i.property).2
    rw [← Nat.factorization_le_iff_dvd hm.ne' (pow_ne_zero _ (hw i (sub i.property)).ne'),
      Finsupp.le_def] at h
    push Not at h
    obtain ⟨l,hl⟩ := h
    have hl' : l ∈ m.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    refine ⟨⟨l,hl'⟩,?_⟩
    simpa [Nat.factorization_pow] using hl
  choose f hf using bad
  have inj : Function.Injective f := by
    intro i j he
    by_contra hij
    have hi := sub i.property
    have hj := sub j.property
    have h := (Nat.factorization_le_iff_dvd hm.ne'
      (mul_ne_zero (hw i hi).ne' (hw j hj).ne')).mpr
      (cross i hi j hj (fun h => hij (Subtype.ext h)))
    rw [Nat.factorization_mul (hw i hi).ne' (hw j hj).ne',Finsupp.le_def] at h
    have hh := h (f j)
    rw [Finsupp.add_apply] at hh
    have h₁ := hf i
    rw [he] at h₁
    have h₂ := hf j
    omega
  simpa [B] using Fintype.card_le_of_injective f inj

/-- The norm parameter v and the cross-product modulus m can differ. -/
theorem force {s q : ι → ℕ} (hp : p.Prime) (hc : ∀ i ∈ S, p.Coprime (4*q i))
    (hq : ∀ i ∈ S, 0 < q i) (hm : 0 < m) (squares : ∀ x : ℕ, m ∣ x^2 → v ∣ x^2)
    (row : ∀ i ∈ S, p+s i=4*q i*W i) (norm : ∀ i ∈ S, s i ∣ p^2+4*q i*v)
    (cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → m ∣ W i * W j)
    (many : m.primeFactors.card < S.card) : Sol p := by
  have hw (i) (hi : i ∈ S) : 0 < W i :=
    Nat.pos_of_mul_pos_left (show 0 < 4*q i*W i by rw [← row i hi]; have := hp.pos; omega)
  by_contra hs
  have full : S.filter (fun i => ¬ m ∣ (W i)^2) = S := by
    apply Finset.filter_true_of_mem
    intro i hi hd
    exact hs (Numerator.Three.scale (hq i hi) ((Numerator.criterion hp (hc i hi)).mpr
      ⟨W i,s i,v,row i hi,squares _ hd,norm i hi⟩))
  have h := count hm hw cross
  rw [full] at h
  omega


/-- For squarefree m the diagonal can be tested at precision m². -/
theorem square (hs : Squarefree m) (x : ℕ) (hx : m ∣ x^2) : m^2 ∣ x^2 :=
  pow_dvd_pow_of_dvd (hs.isRadical 2 x hx) _

/-- The three pairwise products work modulo 6. The theorem produces an
actual solution with the norm parameter 36 without choosing a diagonal. -/
theorem example98641 : Sol 98641 := by
  let W : Fin 3 → ℕ := ![1455,1524,2854]
  let s : Fin 3 → ℕ := ![299,4991,95431]
  have hs : Squarefree 6 := by decide +kernel
  apply force (S:=Finset.univ) (W:=W) (s:=s) (q:=fun _ => 17)
    (m:=6) (v:=6^2) (by norm_num) (by decide) (by decide) (by decide) (square hs)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end ESC.PlacePacking
