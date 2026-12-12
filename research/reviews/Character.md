# Review of the character filters and simultaneous obstructions

**Verdict, December 11, 2026.** I found no gap in [Character.lean](../../ESC/Character.lean) or [Barriers.lean](../../ESC/Barriers.lean). The character tests are necessary conditions. Both can accept an impossible denominator. The simultaneous theorem excludes several fixed search bounds while giving solutions for both inputs.

## Source comparison

- [Pyle, Lemma 2 and Corollary 1](https://doi.org/10.5281/zenodo.24637806) gives the square obstruction and a progression of solvable squares with all specified offsets excluded. Pyle's additional Tier 3 restriction in Theorem 1 and conditional statement for prime inputs in Theorem 2 are outside the Lean result.
- [Liu, Proposition 3](https://github.com/straysheep1228/erdos-straus-prime-squares/blob/main/paper/manuscript.tex) gives the same necessary condition and proposes a density-one converse. The [repository](https://github.com/straysheep1228/erdos-straus-prime-squares) identifies AI assistance, describes its review status, and reports the example $p=29,t=19$. The modular obstruction below is independent of the proposed limiting distribution.
- [Dahan, §4.2](https://arxiv.org/abs/2608.24035v2), [Kastoris, §1](https://doi.org/10.5281/zenodo.24695010) and the [AI-assisted fixed-shift Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii) provide adjacent character and sieve arguments. The prime filter in this project applies to either branch and concerns a prime factor of $x$. Kastoris's Type I condition instead concerns the common divisor of the entire triple. No analytic inference from these sources is needed.

## Mathematical checks

1. **Factor at a coprime shift.** Write $t=4x-n$. With $n\equiv1\bmod4$ and $(n,t)=1$, the shift is positive, odd, and $3\bmod4$. Completion forces a positive divisor $d$ of $(nx)^2$ with $d\equiv-nx\bmod t$. Since $n\equiv4x\bmod t$, the two factors $n,x$ have the same Jacobi symbol and their product has symbol $+1$. Thus $d$ has symbol $-1$ and some prime dividing $nx$ has symbol $-1$ as well. The argument allows composite $t$.
2. **Transfer.** With $n\equiv1\bmod8$, the prime $2$ cannot contribute a negative sign from $x$, since $2\mid x$ would imply $t\equiv7\bmod8$. For an odd prime $q\mid x$, reciprocity gives $(q/t)=(-t/q)=(n/q)$, using Jacobi notation. At prime $n=p$ the assumption $0<x<p$ ensures $(p,t)=1$. If the original negative factor were $p$, equality of the symbols of $p$ and $x$ supplies a negative factor in $x$ anyway. Finally $p\equiv1\bmod4$ gives $(p/q)=(q/p)$.
3. **Square input.** For odd prime $p$, $n=p^2$ satisfies the required congruence modulo eight. The transferred symbol $(p^2/q)$ cannot be negative. Thus the original negative prime must be $p$. The condition $(p,t)=1$ is explicit. If $p\equiv1\bmod t$ that condition follows and the symbol of $p$ is $+1$, excluding the offset.
4. **Simultaneous quantifiers.** Given $B,N$, put $J=\max(B,\operatorname{period}(B))$ with the period from [Claims.lean](../../ESC/Claims.lean). The [sieve theorem](../../ESC/SieveDepth.lean) supplies one prime $p>N$ congruent to $1$ modulo $840J!$. Every $1\le t\le B$ and the entire rectangle period therefore divide $p-1$. Squaring preserves the latter congruence. The rectangle misses both $p$ and $p^2$, and the **square** has no successful offset through $B$. Solvability of $p$ lifts to $p^2$, and both have strict solutions. On the **prime**, all Type II $s$ and all Type I $d$ exceed $B$ in their respective parameterizations. The witness pair $(u,a)=(1,1)$ still works. The theorem leaves open a uniform prime-offset bound and does not exclude small Type I $s$.

## Independent Lean checks

I checked the two source files separately through Lean 4.36.0 with the project's built imports, then checked the five public declarations using the axiom printer. The SHA-256 prefixes were `4dfa01d10836` and `43e0c98346cf`, respectively. All five reported only `propext`, `Classical.choice` and `Quot.sound`.

The following two additional checks compiled separately with the same axiom set. The square example enumerates the 45 divisors of $(29^2\cdot215)^2=29^4\cdot5^2\cdot43^2$ by prime-power exponents, so it rules out every completion of $x=215$. It is a counterexample to a pointwise converse and agrees with Liu's example.

```lean
module
import ESC.Character
import Mathlib.Tactic.NormNum.LegendreSymbol
open ESC
open scoped NumberTheorySymbols

theorem prime_filter_gap :
    Nat.Prime 1201 ∧ 1201 % 8 = 1 ∧ Nat.Prime 101 ∧ Odd (101:ℕ) ∧ 101 ∣ (303:ℕ) ∧
      J(101 | 1201) = -1 ∧ ¬ Completes 1201 303 := by
  exact ⟨by norm_num, by decide, by norm_num, by decide, by decide,
    by norm_num, completion_example_1201.1⟩

theorem square_filter_gap : J(29 | 19) = -1 ∧ ¬ Completes (29^2) 215 := by
  refine ⟨by norm_num, ?_⟩
  intro hs
  obtain ⟨_, d, e, he, hd, _⟩ := (completes_iff_pair (by decide) (by decide)).mp hs
  have div : d ∣ (29^4)*(5^2*43^2) := ⟨e, he.symm⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp div
  obtain ⟨c, f, hc, hf, rfl⟩ := dvd_mul.mp hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hc
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 43)).mp hf
  have check : ∀ a : Fin 5, ∀ b c : Fin 3,
      ¬ 19 ∣ 29^a.val*(5^b.val*43^c.val)+29^2*(215:ℕ) := by decide +kernel
  exact check ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩
    ⟨k,Nat.lt_succ_of_le hk⟩ hd

#print axioms prime_filter_gap
#print axioms square_filter_gap
```

