# Independent review of the final reduction

**Verdict, December 11, 2026.** I found no gap in [AttackTree.lean](../../ESC/AttackTree.lean) or [Remaining.lean](../../ESC/Remaining.lean). The exact target is an implication for each residual prime. The proofs do not establish its conclusion when both Type II tests fail.

## Residual inputs and alternatives

For a prime $p$ satisfying `ThirdResidual`, the six classes give $p\equiv1\pmod{24}$. Thus $M=\lfloor p/4\rfloor$ satisfies $p=4M+1$ and $3\mid M$. The first three offsets are excluded. The next admissible value of $4x-p$ after 11 is 15, so $p+15\le4x$ is correct. The strict upper bound $2x<p$ comes from the least-denominator argument. The odd prime factor with negative Jacobi symbol is forced by a completed denominator. The reverse implication in `residual_iff_hit` needs only the divisor congruence and the denominator window.

The prime reduction loses no possible counterexample. Any failing integer has a failing prime divisor, every failing prime passes the residual filters, and the complete Boolean search has an equivalence theorem on those inputs. Failure of `QuickII` alone cannot be used as a counterexample.

I checked the substitution from `ShortSieve` to `QuickII`. In the branch $s+1=4uad$ set $h=uad$, $r=u^2d$. Then $r\mid h^2$ and $s\mid p+4r$ by $sv=ap+u$. The transfer theorem changes the index when moving to the prescribed-denominator search. It does not require a successful transpose at the same index. Since $3\mid M$, the bound $3i^2\le M+2$ reduces to $3i^2\le M$. The disjunction with `TightI` is inclusive. A successful Type I certificate reconstructs a solution using only its linear equations.

## Product and character

[Elsholtz and Tao, §§2–3](https://arxiv.org/pdf/1107.1010v6#page=11) use coordinates $(a,b,c,d,e,f)$ corresponding to $(a,v,u,d,e,s)$ here. Their Type I map gives denominators $(pavd,aud,vud)$. In the local proof $u<p$ and primality permit cancellation of $p$ in $u\mid p(a+v)$. This supplies $ue=a+v$ and then $se=4a^2d+1$.

If $m=\min(s,e,ud,ua)$ then
$$
m^5\le se(ud)^2(ua)\le 8a^2d(ud)^2(ua)=(2uad)^3<p^3.
$$
The last inequality follows from $4uad=s+p<2p$. This proves the bound for **one** coordinate. The argument even gives $8m^5<5p^3$ using $4a^2d+1\le5a^2d$. I checked the sharper estimate in a separate Lean test. The repository uses the stated weaker bound.

From $4d\mid s+p$ and $p\equiv1\pmod4$, one has $s\equiv3\pmod4$. Then $4a^2d\equiv-1\pmod s$ forces $J(d,s)=-1$, including the exclusion of a zero symbol for $a$. Multiplying the odd modulus $s$ by $4d-1$ preserves this symbol since $J(d,4d-1)=1$. The new modulus agrees with $p$ modulo $4d$, so periodicity gives $J(d,p)=-1$. This includes even $d$.

[Kastoris, Lemma 2.1 and Proposition 2.2](https://doi.org/10.5281/zenodo.24695011) use a normalized parametrization for the **exact gcd**. Here $d$ is a common factor. For example, $p=241$ and $(u,a,s,v,d,e)=(3,3,11,66,7,23)$ satisfy the local conditions but the triple $(334026,63,1386)$ has gcd 63. I verified this example in Lean. The equivalence needs no normalization. [Liu, Proposition 1](https://doi.org/10.5281/zenodo.24885066) gives the related two-branch divisor test. These sources provide comparisons, with no external result assumed by the local proofs.

## Verification

I rebuilt both modules and their twelve local dependencies in a fresh directory with Lean 4.36.0. The 14 public theorems have only subsets of `propext`, `Classical.choice` and `Quot.sound` as axioms. I also checked the following consequences against those imports.

```lean
import ESC.Remaining
open ESC

example : Problem242 ↔ Remaining :=
  problem242_iff_coverage.trans
    (conjecture_iff_coverage.symm.trans conjecture_iff_remaining)

example : ¬ Problem242 ↔ ∃ p, Nat.Prime p ∧ ThirdResidual p ∧
    ¬ QuickII (p/4) ∧ ¬ TightI p := by
  rw [problem242_iff_coverage, ← conjecture_iff_coverage, conjecture_iff_remaining]
  simp [Remaining]
```

As a finite consistency check, I separately enumerated the two Type II tests under the common cutoff and compared their disjunction with unrestricted dual indices $1\le h\le M$ for all 676 primes $p\equiv1\pmod{12}$ below 25,000. Both searches succeeded on all of them. This experiment provides no instance of the difficult hypothesis $\neg\mathrm{QuickII}(M)$. The reviewed SHA-256 prefixes are `2fdf92b65f09` for AttackTree and `e3c18ae9ab64` for Remaining.
