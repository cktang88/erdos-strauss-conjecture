# A shorter complete search for Type II

**Result checked December 11, 2026.** For a prime $p=4M+1$, two searches together detect every instance of Type II solvability. For $p\equiv1\pmod{12}$ each need only run over **$1\le i\le\lfloor\sqrt{(p-1)/12}\rfloor$**. Each index still requires a divisor test. This gives no square-root runtime bound. Type I keeps its full range in the combined criterion.

The proofs are in [Transfer.lean](../ESC/Transfer.lean), namespace `ESC.Transfer`. They connect [TypeII](TypeII.md), [Completion](Completion.md) and [CrossShift](CrossShift.md).

## The index conversion

Use $h$ for the coefficient of a denominator $ph$ and $j$ for the offset in the first denominator $x=M+j$. Given

$$r\mid h^2,\qquad 4h-1\mid p+4r,$$

the correct value of $x$ is

$$x=\frac{ph+r}{4h-1},\qquad 4x-p=\frac{p+4r}{4h-1}.$$

The theorem `dual_to_fixed` proves that $1\le j\le M$, $r\mid x^2$, $x+r=(4j-1)h$ and $x$ has a completion. The opposite map `fixed_to_cert` at prime inputs recovers $h=(x+r)/(4j-1)$. The kernel example `different_indices` has $p=1009,h=10,r=50$. The value $x=260$ works. Using $M+h=262$ instead gives no completion.

## A common cutoff

At a successful first denominator, replace $r$ by $x^2/r$ if necessary so $r\le x$. Both factors obey the same congruence. Equality $r=x$ would force $4j-1\mid2$ by coprimality with $x$, hence $r<x$. The balance equation is $4hj=M+h+j+r$, with $r\mid h^2$.

| Which index is smaller? | Test to run | Bound |
|---|---|---|
| $h\le j$ | $r\mid h^2$ and $4h-1\mid p+4r$ | $3h^2\le M+2$ |
| $j<h$ | $r\mid(M+j)^2$ and $4j-1\mid M+j+r$ | $3j^2\le M+2$ and $4j^2+j\le2M$ |

For $h<j$, $(4h-1)(h+1)\le M+h+h^2$ suffices. On the diagonal $h=j$, the endpoint $r=h^2$ forces $p=(2h-1)(6h-1)$, possible at a prime only for $h=1$. Otherwise $2r\le h^2$ and $2M\ge7h^2-4h\ge6h^2-4$.

For $j<h$, the inequality $(4j-1)(j+1)\le 2x-1$ gives $4j^2+j\le2M$. To obtain the sharper quadratic bound, split at $h=3j-2$.

- If $h\le3j-2$, then $x=(4j-1)h-r\ge h(4j-1-h)\ge(j+1)(3j-2)$. The last difference equals $(h-j-1)(3j-2-h)\ge0$.
- If $h\ge3j-1$, then $2x>(4j-1)h\ge(4j-1)(3j-1)\ge2(j+1)(3j-2)$.

Thus $M=x-j\ge3j^2-2$. If $3\mid M$, both quadratic bounds round down to $3i^2\le M$ for the selected index $i$. Theorem `residual_shortII_iff` proves that testing both rows in this common range is exact.

The proofs `dual_iff_shortII` and `fixed_iff_shortII` identify the disjunction with each unrestricted Type II branch. This argument never assumes that transposing a certificate preserves it. Finally `sol_iff_hybrid` proves the full positive-integer equation equivalent to these tests or a Type I hit at $1\le j\le M$.

## Prior work and checks

[Newton, §§3.1–3.2, equations (3.1) and (3.5)](https://doi.org/10.5281/zenodo.23760689) gives the parameters and the formula for $x$, using the opposite letters for the indices. [Dahan, Theorem 2.1 and equation (3)](https://arxiv.org/pdf/2611.08717v1#page=9) relates a Type II modulus to its complementary shift. [Liu, Proposition 1](https://doi.org/10.5281/zenodo.24885066) gives the fixed-denominator test. The formal contribution here is the bridge between the local Lean modules and the joint cutoff. No claim of priority is intended.

The source search also covered [Dahan's code](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus), the [AI-assisted cross-shift archive](https://github.com/linsen69/erdos-straus-cross-shift), [Foomax's autonomous campaign](https://github.com/Foomax/erdos-straus) and [MathKG-Swarm's Lean library](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/main/lean4/ErdosStraus). None is imported. A fresh import after `lake build ESC.Transfer` reported only `propext`, `Classical.choice` and `Quot.sound` for the eight public theorems.
