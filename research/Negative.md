# Choosing a negative prime in either row

[Lean proof](../ESC/Negative.lean) · [Independent review and valuations](reviews/Negative.md) · [Shorter offset criterion](Leaves.md)

For a prime $p$ in the six Mordell classes, `ESC.Negative.exact` proves that a solution exists exactly when at least one row below has a witness. Use the Legendre symbol $\chi$ modulo $p$. Both rows require a prime $q\ge11$, $\chi(q)=-1$, positive $u,v,d$, $\chi(uv)=1$ and $t\mid u+qv$.

| Row | Equation | Other conditions |
|---|---|---|
| Fixed | $p+t=4quvd$ | $t<p$ |
| Reciprocal | $pt+1=4quvd$ | $t<p^2$, $\chi(d)=-1$ |

The fixed row comes from splitting a divisor of $((p+t)/4)^2$ by a gcd. The reciprocal row uses the Type I factorization. In each case an opposite pair with negative product character supplies a negative prime factor. Remove one copy of it. The remaining two factors must fit **jointly** in the remaining cofactor. Compare [Dahan's two affine rows and reciprocity](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3188-L3254).

The choice of $q$ matters. At $p=2521$ none of nine sorted solutions permits the least nonresidue 11 in these rows. The [earlier ratio search](Ratio.md) has a different test on Type I solutions. Even adding the [supplied primes](GlobalII.md) leaves a [miss at 1449001](Prefix.md) below a common cutoff. [LargeK](LargeK.md) explains the difficulty of retaining $q$ when shortening a large reciprocal offset. The theorem leaves the choice of prime and offset open.
