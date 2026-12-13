module

public import ESC.SecondPrime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
Two conditional bridges. The signatures adapt the statements of
openai/math @ 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/ComparatorChallenges/{ClassicalABC,JacobsthalImproved}.lean.
ClassicalABC credits Copyright 2025 The Formal Conjectures Authors.
See research/OpenAITransfer.md for the source links and license.
The proofs below are local. No external solution module is imported.
-/

namespace ESC.OpenAITransfer
open scoped NumberTheorySymbols

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The uniform constant form of integer abc, at a single epsilon. -/
def UniformABC (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < C * (rad (a*b*c) : ℝ) ^ (1 + ε)

private lemma rad_sub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    rad (a*b) ∣ a * rad b := by
  unfold rad
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  apply dvd_trans _ (mul_dvd_mul (show a.primeFactors.prod id ∣ a from
    Nat.prod_primeFactors_dvd a) (dvd_refl _))
  rw [← Finset.prod_union_inter]
  exact Nat.dvd_mul_right _ _

private lemma support {a b c X K t : ℕ} (_ha : 0 < a) (hb : 0 < b)
    (hX : 0 < X) (hK : 0 < K) (ht : 0 < t)
    (hak : a ∣ K) (hcx : c ∣ t*X) :
    rad (a*b*c) ≤ b*t*rad (X*K) := by
  have hp : 0 < b*(t*(X*K)) := by positivity
  have hd : a*b*c ∣ b*(t*(X*K)) := by
    rw [show b*(t*(X*K)) = K*b*(t*X) by ring]
    exact mul_dvd_mul (mul_dvd_mul hak (dvd_refl b)) hcx
  have hrad : 0 < rad (X*K) :=
    Finset.prod_pos fun i hi => (Nat.mem_primeFactors.mp hi).1.pos
  apply Nat.le_of_dvd (by positivity)
  apply dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hd hp.ne'))
  change rad (b*(t*(X*K))) ∣ _
  rw [Nat.mul_assoc b t]
  exact dvd_trans (rad_sub hb (by positivity)) (mul_dvd_mul (dvd_refl _) (rad_sub ht (by positivity)))

private lemma primitive {a b : ℕ} (h : a.Coprime b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have ha := Nat.coprime_self_add_right.mpr h
  have hb := Nat.coprime_add_self_right.mpr h.symm
  intro i hi j hj hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact h | exact h.symm | exact ha | exact hb | exact ha.symm |
            exact hb.symm | exact (hne rfl).elim

/-- For X=(p+t)/4, K=(pt+1)/4, the fixed gap is H=(t²-1)/4.
The same constant works for all rows and inputs. The conclusion gives prime
support, with no information about the residues of divisors. -/
theorem paired_rows {ε : ℝ} (he : 0 < ε) (abc : UniformABC ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p t X K H : ℕ, 0 < t → 0 < H →
      p+t = 4*X → p*t+1 = 4*K → t^2 = 4*H+1 →
      ((t*X : ℕ) : ℝ) < C * ((H*t*rad (X*K) : ℕ) : ℝ) ^ (1+ε) := by
  obtain ⟨C, hC⟩ := abc
  have hpos : 0 < C := by
    have h := hC 1 1 2 (by decide) (by decide) (by decide)
      (primitive (by decide : Nat.Coprime 1 1)) rfl
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (by positivity) |>.trans
      (by positivity : (0:ℝ) ≤ ((2:ℕ):ℝ)))) h
  refine ⟨C,hpos,?_⟩
  intro p t X K H ht hH hx hk hh
  have hX : 0 < X := by omega
  have hK : 0 < K := by omega
  have link : K+H = t*X := by linarith only [congrArg (t * ·) hx,hk,hh]
  let g := K.gcd H
  let a := K/g
  let b := H/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hK
  have ea : g*a = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K H)
  have eb : g*b = H := Nat.mul_div_cancel' (Nat.gcd_dvd_right K H)
  have ec : g*(a+b) = t*X := by rw [mul_add,ea,eb,link]
  have ha : 0 < a := Nat.pos_of_mul_pos_left (ea.symm ▸ hK : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (eb.symm ▸ hH : 0 < g*b)
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hbound := hC a b (a+b) ha hb (by omega) (primitive hc) rfl
  let R := rad (a*b*(a+b))
  have hs : g*R ≤ H*t*rad (X*K) := by
    rw [← eb, Nat.mul_assoc g b t, Nat.mul_assoc]
    exact Nat.mul_le_mul_left g (support ha hb hX hK ht
      ⟨g,by rw [mul_comm,ea]⟩ ⟨g,by rw [mul_comm (a+b),ec]⟩)
  have hgr : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hgpow : (g:ℝ) ≤ (g:ℝ)^(1+ε) := by
    rw [Real.rpow_add (by positivity : (0:ℝ) < g), Real.rpow_one]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hgr he.le)
  calc
    _ = (g:ℝ)*((a+b:ℕ):ℝ) := by rw [← Nat.cast_mul,ec]
    _ < (g:ℝ)*(C*(R:ℝ)^(1+ε)) := mul_lt_mul_of_pos_left hbound (by positivity)
    _ = C*((g:ℝ)*(R:ℝ)^(1+ε)) := by ring
    _ ≤ C*((g:ℝ)^(1+ε)*(R:ℝ)^(1+ε)) := by gcongr
    _ = C*((g*R:ℕ):ℝ)^(1+ε) := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs) (by positivity)

/-- Signature of family 021's interval predicate, including signed starts. -/
def Window (k B : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < B ∧ (a+i).natAbs.Coprime n

def ImprovedJacobsthal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    ∃ B : ℕ, Window k B ∧
      (B : ℝ) ≤ C * (k : ℝ)^2 / (Real.log (Real.log (3 * (k : ℝ))))^2

/-- For the row K(t+4qj) = q (m+pj), every block of B indices has
a cofactor coprime to N and hence a negative prime outside the list
encoded by N. The bound counts distinct primes, not their powers. -/
theorem fresh {k B p q t m N : ℕ} (win : Window k B) (hp : Odd p)
    (hq : J(q | p) = -1) (eq : p*t+1 = 4*q*m)
    (hn : 0 < N) (hc : p.Coprime N) (hk : N.primeFactors.card ≤ k) (A : ℕ) :
    ∃ i : ℕ, i < B ∧ (m+p*(A+i)).Coprime N ∧
      ∃ r, SecondPrime.Factor p m (A+i) r ∧ ¬ r ∣ N := by
  let z := ((p : ZMod N)⁻¹).val * m
  have hz : p*z ≡ m [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp only [z]
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ZMod.mul_val_inv hc, one_mul]
  obtain ⟨i, hi, hu⟩ := win N hn hk ((z+A : ℕ) : ℤ)
  have hu' : (z+A+i).Coprime N := by
    simpa only [← Nat.cast_add, Int.natAbs_natCast] using hu
  have hme : p*(z+A+i) ≡ m+p*(A+i) [MOD N] := by
    rw [Nat.add_assoc z, Nat.left_distrib]
    exact hz.add_right _
  have hf : (m+p*(A+i)).Coprime N := by
    apply Nat.coprime_of_dvd'
    intro r _ hr hrN
    have hd := (hme.dvd_iff hrN).mpr hr
    have h1 := ((hc.mul_left hu').of_dvd_left hd).eq_one_of_dvd hrN
    exact h1 ▸ dvd_refl _
  obtain ⟨r,hr⟩ := SecondPrime.supply hp hq eq (A+i)
  refine ⟨i,hi,hf,r,hr,?_⟩
  intro hd
  exact hr.1.ne_one ((hf.of_dvd_left hr.2.1).eq_one_of_dvd hd)

/-- Same asymptotic window as the external result, uniformly in all row
parameters. This gives no congruence on the sum of an opposite pair. -/
theorem short_escape (jac : ImprovedJacobsthal) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ B : ℕ,
      (B : ℝ) ≤ C * (k : ℝ)^2 / (Real.log (Real.log (3 * (k : ℝ))))^2 ∧
      ∀ p q t m N : ℕ, Odd p → J(q | p) = -1 → p*t+1 = 4*q*m →
        0 < N → p.Coprime N → N.primeFactors.card ≤ k → ∀ A : ℕ,
          ∃ i : ℕ, i < B ∧ (m+p*(A+i)).Coprime N ∧
            ∃ r, SecondPrime.Factor p m (A+i) r ∧ ¬ r ∣ N := by
  obtain ⟨C,hC,hw⟩ := jac
  refine ⟨C,hC,?_⟩
  intro k hk
  obtain ⟨B,hwin,hB⟩ := hw k hk
  exact ⟨B,hB,fun _ _ _ _ _ => fresh hwin⟩

end ESC.OpenAITransfer
