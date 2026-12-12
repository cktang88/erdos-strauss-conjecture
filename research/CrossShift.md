# What can a failed shift tell us about another shift?

**Checked result.** For a prime $p=4M+1$, write the first denominator as $M+h$. The two branches below give a complete search. Swapping the two indices produces a second certificate only under restrictive conditions. At $p=2521$, **no certificate admits a return in the opposite direction**, even allowing the branch and the auxiliary divisor to change. This disproves a proposed shortcut. The prime itself has a solution.

All theorem names below are in `ESC.CrossShift` in [CrossShift.lean](../ESC/CrossShift.lean). A local Lean 4.36.0 check of the five main declarations reported only `propext`, `Classical.choice` and `Quot.sound`.

## Why test transposition?

The literature and repository search on December 11, 2026 covered cross-shift constraints, obstructions, depth, divisor tests, and computational work on unit fractions.

* [Newton, §3.1, equations (3.1)–(3.2)](https://doi.org/10.5281/zenodo.23760689) gives the Type II parameters below with an ordering restriction. Sections 5.1–5.3 discuss obstacles to forcing success from coprimality and bounded prime support. This module uses both orderings of the last two denominators.
* [Dahan, arXiv:2608.24035v2](https://arxiv.org/abs/2608.24035v2), especially Theorems 3.9 and 4.15, gives a separate depth parameter and a fixed-shift obstruction. [Casafranca](https://github.com/AndyRCC/erdos-straus) reports an extension to all fixed shifts. [Bebeshin](https://doi.org/10.5281/zenodo.24618672) reports arbitrary finite strings of successes and failures at the first quadratic nonresidue shifts. These reports motivated testing an exact relation between two indices that vary with the input.
* The AI-assisted [linsen69 archive, §§2 and 14](https://github.com/linsen69/erdos-straus-cross-shift/blob/988ce4e1df43a880c86da108c748172ec165fb52/MASTER_PROOF.md) supplies the fixed-shift residues and documents the limits of transferring a solution from a local signature. Its factor-triggered exits differ from the index swap studied here. The [MathKG-Swarm Lean library](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/main/lean4/ErdosStraus), [Hughes’s fixed-shift sieve](https://github.com/mathdiscoveries/erdos-straus-type-ii) and [Di Vito’s depth project](https://github.com/DiVitoTommaso/egyptian-fractions-depth) were screened for adjacent formal work. The local proofs use the project's own completion lemma and mathlib. No external repository's proof claims or analytic estimates enter as assumptions.

These are selected sources, with no claim of exhaustive coverage or priority for the identities.

## Two certificates

Throughout, $h,j,d$ are positive integers and $x=M+h$.

| Branch | Balance | Divisibility | Reconstructed denominators |
|---|---|---|---|
| Type II, `Cert` | $4hj=M+h+j+d$ | $d\mid j^2$ | $x,pj,pk$ with $k=xj/d$ |
| Type I, `CertI` | $4hj=h+j+d$ | $d\mid x^2$ | $x,xk/d,pk$ with $k=pj-M$ |

Here the branch names follow the usual count of denominators divisible by $p$ in the prime reduction. The forward constructions also work without primality. The index $j$ has a different interpretation in each row. In Type I, $(4h-1)(4j-1)=4d+1$ encodes the familiar residue $(4h-1)\mid4d+1$.

`Cert.complete` and `CertI.complete` prove positivity, exact division and the polynomial equation. For the converse, `sol_iff_certificates` uses `ESC.sol_iff_branch_short` to choose $p/4<x<p/2$. Now $p$ divides at least one of the other two denominators. Orient that one last. In Type II, cancel $p^2$ and recover $dk=xj$. In Type I, cancellation gives $4xy(k+M)=p(xy+xk+yk)$, so $p\mid k+M$ and the positive multiplier is $j=(k+M)/p$. The theorem allows either row and imposes
$$
h\le M,\qquad d\le (M+h)^2,\qquad 3j\le M+h+d.
$$
Thus one can enumerate all the required parameters for any fixed input. Existence for every $M$ with $4M+1$ prime remains open.

## Same-branch transfer

**Type II.** `Cert.transpose_iff` gives the equivalence
$$
\operatorname{Cert}(M,j,h,d)\iff d\mid M^2
$$
under the hypothesis $\operatorname{Cert}(M,h,j,d)$. In fact $d\mid (M+h)^2$. If a positive integer divides two squares, it also divides the product of their roots and hence the square of the difference. This proves that $d\mid h^2$ and $d\mid M^2$ are equivalent here. By `Cert.of_failed_transpose`, if the search at index $j$ fails, every Type II certificate pointing to $j$ must have $d\nmid M^2$.

A reversible pair can be oriented with $h\le j$, giving $3h^2\le M+2h$. The exact test in `reversible_iff` searches just these $h$ and positive divisors $d\mid\gcd(h^2,M^2)$ satisfying $4h-1\mid M+h+d$.

**Type I.** `CertI.transpose_iff` forces $h=j$. Suppose $h<j$. Then $d$ divides both $(M+h)^2$ and $(M+j)^2$, so $t=(j-h)^2/d$ is a positive integer. The balance gives
$$
j^2+h^2+t(h+j)=(4t+2)hj.
$$
As a quadratic in $j$, the other root is the integer $r=(4t+2)h-t-j$. Its product with $j$ is $h(h+t)>0$, and the quadratic at $h$ is $-2th(2h-1)<0$. Thus $0<r<h$, and $(r,h)$ satisfies the same equation for the same $t$. Lean proves the contradiction by recursion decreasing the smaller index. This descent applies to the two-way condition only.

## A failure even if the branch changes

For $p=2521=4\cdot630+1\equiv1\pmod{840}$, `obstruction_2521` checks primality and the Type II certificate $(h,j,d)=(6,28,8)$. Its denominators are $636,70588,5611746$.

The stronger `no_reverse_2521` excludes **every** $h,j,d,e>0$ with one certificate at $(h,j,d)$ and one at $(j,h,e)$, each using either branch.

* Type II in both directions reduces to the small test above with $h\le14$. Type I in both directions reduces by descent to the diagonal, where $h\le630$ follows from $2h(2h-1)\le(630+h)^2$.
* For a mixed pair orient the Type II row first. Its index satisfies $h\le630$ by `Cert.offset_le`. Choose the smaller of $j,k$ as the multiplier in the finite test. Then $d\le x$ and $j\le2x/(4h-1)$. Recover $k=xj/d$. The kernel checks both possible return indices $r=j,k$ by testing whether $(4h-1)r-h\mid(630+r)^2$. The proof of `mixed_impossible` justifies exchanging the two multiples of $p$, so the bound loses no cases.

The next promising transfer would change an index, for example by transporting a proper factor to a new shift. A proof using transposition alone would miss the example above.
