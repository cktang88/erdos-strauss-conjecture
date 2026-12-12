# Independent review of the small-divisor search

**Verdict, December 11, 2026.** The equivalences in [Completion.lean](../../ESC/Completion.lean) and the mathematical summary in [Completion.md](../Completion.md) agree. I found no gap. This yields a finite decision procedure for each eligible input. The universal success of that procedure remains open.

## Source and scope checks

[Liu, Proposition 1 and the example on pp. 2–3](https://doi.org/10.5281/zenodo.24885066) gives the two divisor classes and the failed completion at $(p,x)=(1201,303)$. [López, p. 3](https://arxiv.org/pdf/2206.10319v4#page=3) gives the older endpoint bound. I also checked [Bello-Hernández, Benito and Fernández, §2](https://arxiv.org/pdf/2606.10922#page=2) for the underlying factorization and [Dahan’s sieve repository](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus) for the distinction between a restricted search and full coverage. The related [Jiang preprint](https://arxiv.org/abs/2609.09204) is marked withdrawn for errors. No step of this review depends on its results.

For positive $n,x$, the product of the two residual factors is $(nx)^2>0$, so the factors used by Lean are positive even when positivity is implicit in the theorem statement. The general test checks both congruences. In the prime case, the hypotheses $2<p$ and $p/4<x<p$ ensure $a=4x-p$ is coprime to $px$. For $p=2,x=1$ this coprimality would fail. For $p=3$ the solution $(2,2,3)$ illustrates why the shorter window needs the extra residue assumption.

## Both directions of the three scans

Take $p=4k+1$ prime, $p/4<x<p$ and $ct=x^2$. At least one factor is at most $x$. The left column below requires a positive divisor $u$ of $x^2$ with $u\le x$.

| Condition on the smaller member | How a hit yields a completion | Why an existing completion is found |
|---|---|---|
| $a\mid u+x$ | Put $c=u$ in Type II. | If $a\mid c+x$ and $c>x$, then $t\equiv-x\pmod a$ by $ct=x^2$ and cancellation of $x$. |
| $a\mid u+(a+1)/4$ | Multiplication by 4 gives $a\mid4u+1$. Use Type I with $c=u$. | If Type I holds for $c\le x$, invert 4 using $(a+1)/4$, an integer since $a\equiv3\pmod4$. |
| $a\mid u+px$ | Put $t=u$ and $c=x^2/u$. Since $(p^2c)t=(px)^2$, the complementary factor obeys $a\mid p^2c+px$. Cancel $p$ and then $x$ to get Type I. | If Type I holds for $c>x$, the same complementary-factor identity yields $a\mid t+px$ with $t<x$. |

For an offset $r$, the initial candidate $a-(r\bmod a)$ belongs to $[1,a]$ even for the zero residue. The bound $\lfloor x/a\rfloor+1$ therefore includes every admissible index, and the explicit $u\le x$ check removes any overshoot. At $p=4k+1$ the outer indices cover exactly $k+1,\ldots,2k$. In the proof excluding $2x\ge p$ for the minimum denominator, the borderline Type I equality would imply $p=4c-1$, contradicting $p\equiv1\pmod4$. The slot bound concerns full loop lengths before any short circuit and gives no estimate for kernel time.

## Independent checks

I compiled copies of Basic and Completion with Lean 4.36.0 in a fresh directory, imported the resulting modules, and used `#print axioms` on all 13 public theorems. The results were subsets of `propext`, `Classical.choice` and `Quot.sound`. The reviewed SHA-256 prefixes were `e43fb4f02f16` for Basic, `6f1cc4727c41` for Completion and `372463955c9a` for the note.

I compared the imported Lean `testFirst` and each `scanResidue` with independent integer loops. For the existence test I sorted the remaining two denominators so $y\le z$. With $b=px$ this forces $b/a<y\le2b/a$. The following Python expressions reproduce the reference values for any admissible $(p,x)$.

```python
a, b = 4*x - p, p*x
exists = any(b*y % (a*y-b) == 0 for y in range(b//a + 1, 2*b//a + 1))
flags = [any(x*x % u == 0 and (u+r) % a == 0 for u in range(1, x+1))
         for r in (x, (a+1)//4, b)]
```

All 1,503 pairs with $p<200$ prime, $p\equiv1\pmod4$ and $p/4<x<p$ agreed. All eight flag combinations occurred. Of those pairs, 1,347 had no completion, and 14, 9 and 70 had only the first, second and third scan succeed respectively. The remaining 63 had multiple hits. The three examples in the note have direct completions $(y,z)$ of $(3027,92828)$, $(8468,4780186)$ and $(1482,11962704)$ in table order. The same loop found none at $(1201,303)$. These finite checks complement the general Lean proofs.
