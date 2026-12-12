module

public import ESC.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
# One divisor search for the two branches

The parameters follow Dahan, arXiv:2608.24035, Theorems 3.9 and 3.14.
We derive the disjunction directly from the equation. In the forward
construction the target residue can be the negative of *any* divisor of n.
-/

namespace ESC

/-- Search a divisor of the linear form `a*n+u` in either residue.
Positivity of `s` is implied by divisibility. -/
def Sieve (n : ℕ) : Prop :=
  ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ s ∣ a*n+u ∧ (4*u*a ∣ s+1 ∨ 4*u*a ∣ s+n)

/-- A mixed divisor certificate. The choices `k = 1` and `k = n` correspond to
the Type II and Type I constructions. -/
theorem sol_of_sieve_divisor {n u a s k : ℕ}
    (hn : 0 < n) (hu : 0 < u) (ha : 0 < a)
    (hk : k ∣ n) (hs : s ∣ a*n+u) (hr : 4*u*a ∣ s+k) : Sol n := by
  obtain ⟨w, hw⟩ := hk
  obtain ⟨v, hv⟩ := hs
  obtain ⟨d, hd⟩ := hr
  have hw' : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hn : 0 < k*w)
  have hk' : 0 < k := Nat.pos_of_mul_pos_right (hw ▸ hn : 0 < k*w)
  have hv' : 0 < v := Nat.pos_of_mul_pos_left (show 0 < s*v by rw [← hv]; positivity)
  have hd' : 0 < d := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by rw [← hd]; positivity)
  have h : 4*u*a*d*v = a*n+u+k*v := by rw [← hd, hv, add_mul]
  refine ⟨d*u*v, n*d*a*v, w*d*a*u, by positivity, by positivity, by positivity, ?_⟩
  unfold Eqn
  calc
    _ = (4*u*a*d*v)*(n*w*d^2*u*v*a) := by ring
    _ = (a*n+u+k*v)*(n*w*d^2*u*v*a) := by rw [h]
    _ = _ := by rw [hw]; ring

theorem sol_of_sieve {n : ℕ} (hn : 0 < n) (h : Sieve n) : Sol n := by
  obtain ⟨u, a, s, hu, ha, hs, hres⟩ := h
  rcases hres with h₁ | h₂
  · exact sol_of_sieve_divisor hn hu ha (one_dvd _) hs h₁
  · exact sol_of_sieve_divisor hn hu ha (dvd_refl _) hs h₂

/-- Turn a pair of complementary denominator factors and a shift into a
sieve certificate. Here `c = 4*x-p` and `k` is the factor split off at p. -/
private theorem sieve_of_shift {p x c u v k : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hk : k = 1 ∨ k = p) (he : c+p = 4*x)
    (hx : u*v ∣ x) (hc : c ∣ u+k*v) : Sieve p := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨d, hd⟩ := hx
  have ha' : 0 < a := Nat.pos_of_mul_pos_left (show 0 < c*a by rw [← ha]; positivity)
  have ht : (4*u*a*d)*v = a*p+u+k*v := by
    calc
      _ = (4*x)*a := by rw [hd]; ring
      _ = (c+p)*a := by rw [he]
      _ = _ := by rw [add_mul, ← ha]; ring
  have hle : k ≤ 4*u*a*d :=
    Nat.le_of_mul_le_mul_right (show k*v ≤ 4*u*a*d*v by rw [ht]; omega) hv
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨u, a, s, hu, ha', ⟨v, ?_⟩, ?_⟩
  · rw [hs, add_mul] at ht
    omega
  · have h : 4*u*a ∣ s+k := ⟨d, by omega⟩
    rcases hk with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h

/-- Reduce the final two denominators by their gcd. -/
private theorem sieve_of_small_first {p x y z : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hlt : x < p)
    (h : Eqn p x y z) : Sieve p := by
  have hp' := hp.pos
  unfold Eqn at h
  have hp4 : p < 4*x := by
    apply Nat.lt_of_mul_lt_mul_right (a := y*z)
    linarith only [h, show 0 < p*x*(y+z) by positivity]
  let c := 4*x-p
  have he : c+p = 4*x := Nat.sub_add_cancel hp4.le
  have hpx : p.Coprime (4*x) := by
    have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have h4 : p.Coprime 4 := h2.mul_right h2
    exact h4.mul_right (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx hlt))
  have hcp : c.Coprime p := (Nat.coprime_sub_self_left hp4.le).mpr hpx.symm
  have hcx : c.Coprime x := by
    have hc4 : c.Coprime (4*x) := by
      conv_rhs => rw [← he]
      exact Nat.coprime_self_add_right.mpr hcp
    exact hc4.coprime_dvd_right (Nat.dvd_mul_left x 4)
  obtain ⟨g, r, t, hg, hrt, hy', hz'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
  have hr : 0 < r := Nat.pos_of_mul_pos_right (hy' ▸ hy : 0 < r*g)
  have ht : 0 < t := Nat.pos_of_mul_pos_right (hz' ▸ hz : 0 < t*g)
  have hred : c * (g*(r*t)) = p*x*(r+t) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    have h' : c*(y*z) = p*x*(y+z) := by
      linarith only [h, congrArg (fun m => m*(y*z)) he]
    rw [hy', hz'] at h'
    linarith only [h']
  have hsum : c ∣ r+t := (hcp.mul_right hcx).dvd_of_dvd_mul_left
    ⟨g*(r*t), hred.symm⟩
  have hprod : r*t ∣ p*x := by
    have hco : (r*t).Coprime (r+t) :=
      (Nat.coprime_self_add_right.mpr hrt).mul_left (Nat.coprime_add_self_right.mpr hrt.symm)
    exact hco.dvd_of_dvd_mul_right ⟨c*g, by rw [← hred]; ring⟩
  by_cases hpt : p ∣ r*t
  · rcases hp.dvd_mul.mp hpt with hpr | hpt
    · obtain ⟨v, rfl⟩ := hpr
      have hv := Nat.pos_of_mul_pos_left hr
      have hx' : t*v ∣ x := Nat.dvd_of_mul_dvd_mul_left hp' (by
        rw [mul_comm t v, ← mul_assoc]; exact hprod)
      exact sieve_of_shift ht hv (Or.inr rfl) he hx' (by rw [add_comm]; exact hsum)
    · obtain ⟨v, rfl⟩ := hpt
      have hv := Nat.pos_of_mul_pos_left ht
      have hx' : r*v ∣ x := Nat.dvd_of_mul_dvd_mul_left hp' (by
        rw [mul_left_comm]; exact hprod)
      exact sieve_of_shift hr hv (Or.inr rfl) he hx' hsum
  · have hx' := (hp.coprime_iff_not_dvd.mpr hpt).symm.dvd_of_dvd_mul_left hprod
    exact sieve_of_shift hr ht (Or.inl rfl) he hx' (by simpa using hsum)

/-- Dahan's two residue tests together are necessary and sufficient at
every odd prime. No truncation, bound on the least shift, or positive-density
hypothesis enters this equivalence. -/
theorem sol_iff_sieve {p : ℕ} (hp : p.Prime) (ho : 2 < p) : Sol p ↔ Sieve p := by
  refine ⟨?_, sol_of_sieve hp.pos⟩
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have hlt : x < p ∨ y < p ∨ z < p := by
    by_contra! hge
    unfold Eqn at h
    linarith only [h, Nat.mul_le_mul_right (y*z) hge.1,
      Nat.mul_le_mul_right (x*z) hge.2.1, Nat.mul_le_mul_right (x*y) hge.2.2,
      show 0 < x*y*z by positivity]
  rcases hlt with hlt | hlt | hlt
  · exact sieve_of_small_first hp ho hx hy hz hlt h
  · exact sieve_of_small_first hp ho hy hx hz hlt (by unfold Eqn at *; linarith only [h])
  · exact sieve_of_small_first hp ho hz hx hy hlt (by unfold Eqn at *; linarith only [h])


/-- A complete finite search on the residual primes. The inequalities apply
to a suitably oriented certificate, not necessarily to every certificate. -/
def ShortSieve (p : ℕ) : Prop :=
  ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ 0 < s ∧ s < p ∧ 2*u*a < p ∧
    s ∣ a*p+u ∧ (4*u*a ∣ s+1 ∨ 4*u*a ∣ s+p)

private theorem shortSieve_of_oriented {p u a v d k : ℕ}
    (hp : 0 < p) (hu : 0 < u) (ha : 0 < a) (hd : 0 < d)
    (hk : k = 1 ∨ k = p) (hlt : a < v)
    (he : 4*u*a*d*v = a*p+u+k*v) : ShortSieve p := by
  have hv : 0 < v := by omega
  have hk' : k ≤ p := by omega
  have hu' : u < p := by
    have hav : a ≤ a*v := Nat.le_mul_of_pos_right a hv
    have hva : v ≤ a*v := Nat.le_mul_of_pos_left v ha
    have havd : a*v ≤ a*v*d := Nat.le_mul_of_pos_right _ hd
    have h1 : 1 ≤ a*v*d := by exact (show 0 < a*v*d by positivity)
    have h2 := Nat.mul_le_mul_right v hk'
    apply Nat.lt_of_mul_lt_mul_right (a := a*v*d)
    linarith only [he, h2, Nat.mul_le_mul_right p hav, Nat.mul_le_mul_right p hva,
      Nat.mul_le_mul_right p havd, Nat.mul_le_mul_right u h1,
      show 0 < p*a*v*d by positivity]
  have hle : k ≤ 4*u*a*d :=
    Nat.le_of_mul_le_mul_right (show k*v ≤ 4*u*a*d*v by rw [he]; omega) hv
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
  rw [hs, add_mul] at he
  have he' : a*p+u = s*v := by omega
  have hsp : 0 < s := Nat.pos_of_mul_pos_right (show 0 < s*v by rw [← he']; positivity)
  have hsl : s < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [← he']
    linarith only [hu', Nat.mul_le_mul_right p (show a+1 ≤ v from hlt)]
  have hbound : 2*u*a < p := by
    have hle' := Nat.le_mul_of_pos_right (4*u*a) hd
    linarith only [hle', hs, hk', hsl]
  refine ⟨u, a, s, hu, ha, hsp, hsl, hbound, ⟨v, he'⟩, ?_⟩
  have h : 4*u*a ∣ s+k := ⟨d, by omega⟩
  rcases hk with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

/-- The diagonal of the Type I parameters would force a divisor of p
strictly bigger than 1 and congruent to 3 modulo 4. -/
private theorem typeI_off_diagonal {p u a v d : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (ha : 0 < a) (hd : 0 < d) (he : 4*u*a*d*v = a*p+u+p*v) : a ≠ v := by
  rintro rfl
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le
    (show 0 < 4*(a*a*d) by positivity)
  have hbig : 1 < q := by
    have : 0 < a*a*d := by positivity
    omega
  have hdiv : q ∣ p := by
    have hmul : q*u = p*(2*a) := by
      linarith only [he, congrArg (fun m => m*u) hq]
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right q p)).mpr
    exact ⟨u*(2*a*d), by
      linarith only [congrArg (fun m => m*(2*a*d)) hmul, congrArg (fun m => m*p) hq]⟩
  have := (hp.dvd_iff_eq (by omega : q ≠ 1)).mp hdiv
  omega

private theorem shortSieve_of_normal {p u a v d k : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (hu : 0 < u) (ha : 0 < a) (hv : 0 < v) (hd : 0 < d)
    (hk : k = 1 ∨ k = p) (he : 4*u*a*d*v = a*p+u+k*v) : ShortSieve p := by
  by_cases hlt : a < v
  · exact shortSieve_of_oriented hp.pos hu ha hd hk hlt he
  rcases hk with rfl | rfl
  · -- Type II. The shift 4uvd-p is at least three, so a ≤ (u+v)/3.
    have hl : a < u := by
      have hl' : p < 4*(u*v*d) := by
        apply Nat.lt_of_mul_lt_mul_right (a := a)
        linarith only [he, hu, hv]
      have hshift : p+3 ≤ 4*(u*v*d) := by omega
      linarith only [he, Nat.mul_le_mul_right a hshift, hlt, ha]
    exact shortSieve_of_oriented hp.pos hv ha hd (Or.inl rfl) hl (by linarith only [he])
  · -- Type I. Interchange a and v, which are unequal by the previous lemma.
    have hl : v < a := lt_of_le_of_ne (le_of_not_gt hlt)
      (typeI_off_diagonal hp hm ha hd he).symm
    exact shortSieve_of_oriented hp.pos hu hv hd (Or.inr rfl) hl (by linarith only [he])

/-- At a prime p congruent to 1 modulo 4, a witness in either branch can
be reoriented so s < p and 2ua < p. The equivalence only needs one branch.
This cutoff applies even when the shifted integer exceeds p. -/
theorem sol_iff_shortSieve {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    Sol p ↔ ShortSieve p := by
  have hp2 := hp.two_le
  rw [sol_iff_sieve hp (by omega)]
  constructor
  · rintro ⟨u, a, s, hu, ha, ⟨v, hv⟩, hr⟩
    have hv' : 0 < v := Nat.pos_of_mul_pos_left (show 0 < s*v by rw [← hv]; positivity)
    obtain ⟨k, hk, d, hd⟩ : ∃ k, (k = 1 ∨ k = p) ∧ 4*u*a ∣ s+k := by
      rcases hr with hi | hi
      · exact ⟨1, Or.inl rfl, hi⟩
      · exact ⟨p, Or.inr rfl, hi⟩
    have hk' : 0 < k := by omega
    have hd' := Nat.pos_of_mul_pos_left (show 0 < 4*u*a*d by rw [← hd]; positivity)
    exact shortSieve_of_normal hp hm hu ha hv' hd' hk (by rw [← hd, hv, add_mul])
  · rintro ⟨u, a, s, hu, ha, _, _, _, hs, hr⟩
    exact ⟨u, a, s, hu, ha, hs, hr⟩


/-! ## Compression to a sweep over one common modulus

One divisor of a square replaces the search over pairs (u,a). For
Type II the square is h², independent of the prime under test. For
Type I it is (P+h)², where p = 4P+1. -/

/-- The divisor at a given modulus is compressed by the identity
`(4ud)(ap+u) = sp + kp + 4u²d`. -/
private theorem compress {p k u a s : ℕ} (hs : s ∣ a*p+u) (hd : 4*u*a ∣ s+k) :
    ∃ m r : ℕ, s+k = 4*m ∧ r ∣ m^2 ∧ s ∣ k*p+4*r := by
  obtain ⟨d, hd⟩ := hd
  refine ⟨u*a*d, u^2*d, by rw [hd]; ring, ⟨a^2*d, by ring⟩, ?_⟩
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right s p)).mpr
  rw [show s*p+(k*p+4*(u^2*d)) = (4*u*d)*(a*p+u) by
    linarith only [congrArg (fun t => t*p) hd]]
  exact Nat.dvd_mul_left_of_dvd hs _

/-- Rebuild a certificate from a divisor of the square. Divide r and m by
their gcd g. Since r divides m², the reduced numerator u divides g. -/
theorem sol_of_square_modulus {n s k m r : ℕ}
    (hn : 0 < n) (hk : k ∣ n) (hco : s.Coprime k)
    (he : s+k = 4*m) (hr : r ∣ m^2) (hs : s ∣ k*n+4*r) : Sol n := by
  have hkp := Nat.pos_of_dvd_of_pos hk hn
  have hm : 0 < m := by omega
  have hrp := Nat.pos_of_dvd_of_pos hr (show 0 < m^2 by positivity)
  obtain ⟨g, u, a, hg, hua, hu, ha⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left m hrp)
  have hup := Nat.pos_of_mul_pos_right (hu ▸ hrp : 0 < u*g)
  have hap := Nat.pos_of_mul_pos_right (ha ▸ hm : 0 < a*g)
  have hug : u ∣ g := by
    have h : u*g ∣ (a*a*g)*g := by
      rw [← hu, show a*a*g*g = (a*g)^2 by ring, ← ha]
      exact hr
    exact (hua.mul_right hua).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg h)
  have hsg : s.Coprime (4*g) := by
    have hsk : s.Coprime (s+k) := Nat.coprime_self_add_right.mpr hco
    exact hsk.coprime_dvd_right ⟨a, by rw [he, ha]; ring⟩
  have hlin : s ∣ a*n+u := by
    apply hsg.dvd_of_dvd_mul_left
    rw [show 4*g*(a*n+u) = s*n+(k*n+4*r) by
      rw [hu]; rw [ha] at he
      linarith only [congrArg (fun t => t*n) he]]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) hs
  apply sol_of_sieve_divisor hn hup hap hk hlin
  obtain ⟨d, hd⟩ := hug
  exact ⟨d, by rw [he, ha, hd]; ring⟩

/-- Test all moduli s = 4h−1 below p in one pass. -/
def DualSweep (p : ℕ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧ h ≤ p/4 ∧
    ((∃ r : ℕ, r ∣ h^2 ∧ 4*h-1 ∣ p+4*r) ∨
     (∃ r : ℕ, r ∣ (p/4+h)^2 ∧ 4*h-1 ∣ p^2+4*r))

/-- Exact for every prime congruent to 1 modulo 4. -/
theorem sol_iff_dualSweep {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    Sol p ↔ DualSweep p := by
  constructor
  · intro hsol
    obtain ⟨u, a, s, _, _, hs, hlt, _, hd, hr⟩ := (sol_iff_shortSieve hp hm).mp hsol
    rcases hr with hr | hr
    · obtain ⟨m, r, he, hsq, hc⟩ := compress hd hr
      rw [one_mul] at hc
      exact ⟨m, by omega, by omega, .inl ⟨r, hsq, by rwa [show 4*m-1 = s by omega]⟩⟩
    · obtain ⟨m, r, he, hsq, hc⟩ := compress hd hr
      let h := (s+1)/4
      have h₀ : 4*h-1 = s := by unfold h; omega
      have h₁ : p/4+h = m := by unfold h; omega
      refine ⟨h, by unfold h; omega, by unfold h; omega, .inr ⟨r, ?_, ?_⟩⟩
      · rwa [h₁]
      · rwa [h₀, pow_two]
  · rintro ⟨h, h₁, h₂, ⟨r, hsq, hc⟩ | ⟨r, hsq, hc⟩⟩
    · exact sol_of_square_modulus hp.pos (one_dvd p) (Nat.coprime_one_right (4*h-1))
        (by omega) hsq (by simpa using hc)
    · have hco : (4*h-1).Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      exact sol_of_square_modulus hp.pos (dvd_refl p) hco (by omega) hsq (by rwa [← pow_two])

end ESC
