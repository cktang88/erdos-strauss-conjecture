module

public import ESC.Completion
public import ESC.Mordell
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-!
# Divisor residues at a prescribed denominator

For a reduced residual fraction t/(n*x), completion is equivalent to
a pair of opposite divisor residues. Failure bounds both the size of
the support and the number of factors acting nontrivially on it.
See research/Saturation.md for sources and scope.
-/

namespace ESC

/-- Distinct residues of positive divisors of b modulo t. -/
def divisorSupport (t b : ℕ) : Finset (ZMod t) :=
  b.divisors.image fun d : ℕ => (d : ZMod t)

private theorem mem_support {t b : ℕ} (hb : 0 < b) {a : ZMod t} :
    a ∈ divisorSupport t b ↔ ∃ d : ℕ, d ∣ b ∧ (d : ZMod t) = a := by
  simp [divisorSupport, Nat.mem_divisors, hb.ne']

/-- Rav's divisor-pair criterion in the reduced case, including composite inputs. -/
theorem atOffset_iff_opposite {n t x : ℕ} (hn : 0 < n) (hx : n + t = 4*x)
    (hc : t.Coprime (n*x)) :
    AtOffset n t ↔ ∃ a ∈ divisorSupport t (n*x), -a ∈ divisorSupport t (n*x) := by
  have hxp : 0 < x := by omega
  have hb := Nat.mul_pos hn hxp
  constructor
  · rintro ⟨w, y, z, hw, _, hy, hz, he⟩
    have : w = x := by omega
    subst w
    obtain ⟨_, d, e, hde, hd, _⟩ :=
      (completes_iff_pair hn hxp).mp ⟨y, z, hy, hz, he⟩
    rw [show 4*x-n = t by omega] at hd
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp (show d ∣ (n*x)*(n*x) from ⟨e, hde.symm⟩)
    obtain ⟨w, hw⟩ := hv
    have hv' : v ∣ n*x := ⟨w, hw⟩
    have hsum : t ∣ u+w := by
      apply (hc.of_dvd_right hv').dvd_of_dvd_mul_left
      rw [mul_add, mul_comm v u, huv, ← hw]
      exact hd
    refine ⟨u, (mem_support hb).mpr ⟨u, hu, rfl⟩,
      (mem_support hb).mpr ⟨w, ⟨v, hw.trans (mul_comm ..)⟩, ?_⟩⟩
    rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hsum
  · rintro ⟨a, ha, hneg⟩
    obtain ⟨u, hu, rfl⟩ := (mem_support hb).mp ha
    obtain ⟨v, hv, he⟩ := (mem_support hb).mp hneg
    apply atOffset_of_pair hn hx hu hv
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, he, add_neg_cancel]

private theorem unit_of_support {t b : ℕ} (hb : 0 < b) (hc : t.Coprime b)
    {a : ZMod t} (ha : a ∈ divisorSupport t b) : IsUnit a := by
  obtain ⟨d, hd, rfl⟩ := (mem_support hb).mp ha
  exact (ZMod.isUnit_iff_coprime d t).mpr (hc.of_dvd_right hd).symm

/-- With no completion the support occupies at most half the units. -/
theorem support_bound_of_no_offset {n t x : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hx : n+t = 4*x) (hc : t.Coprime (n*x)) (hf : ¬ AtOffset n t) :
    2 * (divisorSupport t (n*x)).card ≤ t.totient := by
  have : NeZero t := ⟨ht.ne'⟩
  let S := divisorSupport t (n*x)
  let U := (Finset.univ : Finset (ZMod t)ˣ).image Units.val
  have hU : U.card = t.totient := by
    unfold U
    rw [Finset.card_image_of_injective _ Units.val_injective,
      Finset.card_univ, ZMod.card_units_eq_totient]
  have hunit : ∀ a ∈ S, IsUnit a := by
    exact fun _ ha => unit_of_support (Nat.mul_pos hn (by omega)) hc ha
  have hsub : S ∪ S.image Neg.neg ⊆ U := by
    intro a ha
    have ha' : IsUnit a := by
      rcases Finset.mem_union.mp ha with h | h
      · exact hunit a h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact (hunit b hb).neg
    obtain ⟨u, hu⟩ := ha'
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩
  have hdis : Disjoint S (S.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro a ha hn'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn'
    exact hf ((atOffset_iff_opposite hn hx hc).mpr ⟨b, hb, ha⟩)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ neg_injective,
    hU, ← two_mul] at h
  exact h

/-- The multiplicative periods of the divisor residues. -/
def supportPeriods (t b : ℕ) : Finset (ZMod t) :=
  (divisorSupport t b).filter fun k =>
    (divisorSupport t b).image (k * ·) = divisorSupport t b

private theorem period_mul {t b : ℕ} {k a : ZMod t} (hk : k ∈ supportPeriods t b)
    (ha : a ∈ divisorSupport t b) : k*a ∈ divisorSupport t b := by
  rw [← (Finset.mem_filter.mp hk).2]
  exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

private def spread (t b m : ℕ) : Finset (ZMod t) :=
  (supportPeriods t b).biUnion fun k => (divisorSupport t m).image (k * ·)

private theorem spread_mono {t b m l : ℕ} (hl : 0 < l) (h : m ∣ l) :
    spread t b m ⊆ spread t b l := by
  intro a ha
  obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨d, hd, rfl⟩ := (mem_support (Nat.pos_of_dvd_of_pos h hl)).mp hu
  exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr
    ⟨d, (mem_support hl).mpr ⟨d, hd.trans h, rfl⟩, rfl⟩⟩

private theorem spread_step {t b m q : ℕ} (hb : 0 < b) (hc : t.Coprime b)
    (hd : q*m ∣ b) (hq : (q : ZMod t) ∉ supportPeriods t b) :
    (spread t b m).card + (supportPeriods t b).card ≤ (spread t b (q*m)).card := by
  have hqm := Nat.pos_of_dvd_of_pos hd hb
  have hm := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left m q) hqm
  have hq' : (q : ZMod t) ∈ divisorSupport t b :=
    (mem_support hb).mpr ⟨q, (Nat.dvd_mul_right q m).trans hd, rfl⟩
  -- Some divisor residue escapes after multiplication by q.
  have hmove : ∃ a ∈ divisorSupport t b, (q : ZMod t)*a ∉ divisorSupport t b := by
    by_contra! h
    apply hq
    refine Finset.mem_filter.mpr ⟨hq', Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr h) ?_⟩
    rw [Finset.card_image_of_injective _ (unit_of_support hb hc hq').mul_right_injective]
  obtain ⟨a, ha, hout⟩ := hmove
  obtain ⟨d, hd', rfl⟩ := (mem_support hb).mp ha
  obtain ⟨r, hr⟩ := (Nat.dvd_mul_left m q).trans hd
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp (hr ▸ hd' : d ∣ m*r)
  let w : ZMod t := ↑(q*u)
  have hw : w ∈ divisorSupport t (q*m) :=
    (mem_support hqm).mpr ⟨q*u, Nat.mul_dvd_mul_left q hu, rfl⟩
  have hwu : IsUnit w := unit_of_support hb hc ((mem_support hb).mpr
    ⟨q*u, (Nat.mul_dvd_mul_left q hu).trans hd, rfl⟩)
  let extra := (supportPeriods t b).image (· * w)
  -- If a new residue were already present, multiplying by v would put the
  -- escaping divisor back in the support, up to a multiplicative period.
  have hdis : Disjoint (spread t b m) extra := by
    apply Finset.disjoint_left.mpr
    intro a ha he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hj, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp ha
    obtain ⟨i, hi, rfl⟩ := (mem_support hm).mp hs
    have hin : k*((q : ZMod t)*↑(u*v)) ∈ divisorSupport t b := by
      rw [Nat.cast_mul, ← mul_assoc (q : ZMod t), ← Nat.cast_mul, ← mul_assoc,
        show (↑(q*u) : ZMod t) = w from rfl, ← heq, mul_assoc, ← Nat.cast_mul]
      exact period_mul hj ((mem_support hb).mpr ⟨i*v, hr.symm ▸ Nat.mul_dvd_mul hi hv, rfl⟩)
    rw [← (Finset.mem_filter.mp hk).2] at hin
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hin
    exact hout ((unit_of_support hb hc (Finset.mem_filter.mp hk).1).mul_right_injective he ▸ hz)
  have hsub : spread t b m ∪ extra ⊆ spread t b (q*m) := by
    refine Finset.union_subset (spread_mono hqm (Nat.dvd_mul_left m q)) ?_
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, show extra.card = (supportPeriods t b).card from
    Finset.card_image_of_injective _ hwu.mul_left_injective] at h
  exact h

/-- Every factor outside the periods contributes at least a full period orbit.
The factors need not be distinct or prime, but their product must divide b. -/
theorem support_growth {t b : ℕ} (hb : 0 < b) (hc : t.Coprime b) (L : List ℕ)
    (hd : L.prod ∣ b) (hL : ∀ q ∈ L, (q : ZMod t) ∉ supportPeriods t b) :
    (L.length + 1) * (supportPeriods t b).card ≤ (divisorSupport t b).card := by
  have hsub : spread t b L.prod ⊆ divisorSupport t b := by
    intro a ha
    obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp (spread_mono hb hd ha : a ∈ spread t b b)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact period_mul hk hu
  apply le_trans _ (Finset.card_le_card hsub)
  clear hsub
  induction L with
  | nil =>
    rw [List.length_nil, zero_add, one_mul, List.prod_nil]
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr
      ⟨1, (mem_support Nat.one_pos).mpr ⟨1, dvd_refl _, Nat.cast_one⟩, mul_one _⟩⟩
  | cons q L ih =>
    rw [List.prod_cons] at hd ⊢
    rw [List.length_cons, Nat.add_mul, one_mul]
    have ih' := ih ((Nat.dvd_mul_left _ _).trans hd) (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    exact (Nat.add_le_add_right ih' _).trans (spread_step hb hc hd (hL _ List.mem_cons_self))

/-- A necessary condition for failure at a prescribed reduced offset.
Multiplicities count, including those from the factor n of the denominator n*x. -/
theorem period_bound_of_no_offset {n t x : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hx : n+t = 4*x) (hc : t.Coprime (n*x)) (hf : ¬ AtOffset n t)
    (L : List ℕ) (hd : L.prod ∣ n*x)
    (hL : ∀ q ∈ L, (q : ZMod t) ∉ supportPeriods t (n*x)) :
    2 * ((L.length + 1) * (supportPeriods t (n*x)).card) ≤ t.totient :=
  (Nat.mul_le_mul_left 2 (support_growth (Nat.mul_pos hn (by omega)) hc L hd hL)).trans
    (support_bound_of_no_offset hn ht hx hc hf)

end ESC
