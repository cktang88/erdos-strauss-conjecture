# Independent review of Type II transfer

**Verdict, December 11, 2026.** I found no gap in [Transfer.lean](../../ESC/Transfer.lean) or [the accompanying argument](../Transfer.md). During review we sharpened both index bounds to $3i^2\le M+2$. For $p=4M+1\equiv1\pmod{12}$ this becomes $3i^2\le M$. Both tests still require divisor searches. The Type I alternative keeps its full range.

## Sources and interpretation

I compared the local formulas with [Dahan's quadratic duality, Theorem 2.1](https://arxiv.org/pdf/2611.08717v1#page=9), [Newton's cross-shift work](https://doi.org/10.5281/zenodo.23760689), the [linsen69 fixed-shift targets](https://github.com/linsen69/erdos-straus-cross-shift), and the [Math Discoveries Lean branch classification](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean). [Murakami's recent depth result](https://hexagonmath.org/2612.00878) concerns a Type II witness modulus. It does not equate that modulus to the offset in the first denominator.

* With $x=M+j$, the identity $(4h-1)x=ph+r$ maps the dual congruence to $x+r=(4j-1)h$. The argument for $r\mid h^2$ in the reverse direction uses $\gcd(4j-1,x)=1$. Primality and $1\le j\le M$ supply this. At $p=1009$ the dual hit $(h,r)=(10,50)$ maps to $j=8$, not $j=10$.
* Replacing $r$ by $x^2/r$ preserves the fixed congruence because $x$ is a unit modulo $4j-1$. The midpoint $r=x$ is excluded, since then $4j-1$ would divide 2. Changing the factor can change $h$. The proof of the cutoff first normalizes the factor and then compares the indices.
* For $j<h\le3j-2$, the nonnegative product $(h-j-1)(3j-2-h)$ gives $x\ge(j+1)(3j-2)$. For $h\ge3j-1$ use $2x>(4j-1)(3j-1)$ and $6j^2-9j+5>0$. For $h<j$ use $r\le h^2$. On the diagonal $h=j$, either $2r\le h^2$ or $p=(2h-1)(6h-1)$, forcing $h=1$ at a prime. These are the sharper bounds integrated during this review.
* The exceptional endpoint $p=5$ has $h=j=r=1$. At $p=41$ both $h=j=2,r=2$ and $j=2,h=3,r=9$ attain $3\min(h,j)^2=M+2$. These are equality examples for the individual bounds. They do not establish optimality of the smallest successful search depth.
* As an independent arithmetic check, I enumerated all 4,192 fixed Type II divisor hits at the 180 primes $p\equiv1\pmod4$ through 2,500. Every normalized pair satisfied the common bound. A separate scan of both short tests found a Type II hit for each of 4,783 such primes through 100,000. For instance $p=3361$ passes only the fixed test in the shortened range, at $j=1,r=29$ with $h=290$. These computations are finite checks.

## Fresh Lean verification

I copied Basic, Completion, CrossShift, TypeII and Transfer into a temporary tree and compiled each with Lean 4.36.0, then imported the newly built modules. The eight public Transfer theorems and the extra bridge below reported only `propext`, `Classical.choice` and `Quot.sound`. The reviewed SHA-256 prefixes are `726ed035ae31` for Transfer and `2286a201ab3e` for the accompanying note.

This additional check makes the existential meaning of Type II explicit. After permutation exactly two denominators are multiples of the prime. It compiled independently and is included here as a review check.

```lean
import ESC.Transfer
open ESC ESC.Transfer ESC.CrossShift
theorem exactTypeII {M : ℕ} (hp : (4*M+1).Prime) :
    ShortII M ↔ ∃ x h k : ℕ, 0 < x ∧ 0 < h ∧ 0 < k ∧ ¬ (4*M+1) ∣ x ∧
      Eqn (4*M+1) x ((4*M+1)*h) ((4*M+1)*k) := by
  rw [← fixed_iff_shortII hp]
  constructor
  · rintro ⟨j,r,hj,hj',hit⟩
    obtain ⟨h,c⟩ := fixed_to_cert hp hj hj' hit
    obtain ⟨k,hk,_,eq⟩ := c.complete
    exact ⟨M+j,h,k,by omega,c.factor,hk,Nat.not_dvd_of_pos_of_lt (by omega) (by omega),eq⟩
  · rintro ⟨x,h,k,hx,hh,hk,hnd,eq⟩
    have hl := ((completes_iff_pair hp.pos hx).mp
      ⟨_,_,by positivity,by positivity,eq⟩).1
    obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le (show M ≤ x by omega)
    have hj : 0 < j := by omega
    subst x
    obtain ⟨r,c⟩ := (characterize hp hnd hj hh).mp ⟨k,hk,eq⟩
    obtain ⟨i,hi,hi',hit,_⟩ :=
      dual_to_fixed hh ((dual_iff_cert hh).mpr ⟨j,c⟩)
    exact ⟨i,r,hi,hi',hit⟩
```
