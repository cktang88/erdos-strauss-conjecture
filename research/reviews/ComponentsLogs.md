# Review of the last-digit argument

**The finite theorem passes.** I checked [the note](../ComponentsLogs.md) at SHA-256 prefix 743516f968a9. One clarification concerns pairs with the extra factor $p$. A reflected ratio $a/b=-p$ with $a,b\mid W$ already gives an opposite pair $a,pb$ among divisors of $pqW$. The negative test on $qW$ has narrower scope. At the two examples this larger pair test succeeds automatically.

## Hypotheses and checks

* The principal-unit digit law uses precisely $\ell\mid S$. The map $c\mapsto1+Sc\bmod\ell S$ is an injective additive-to-multiplicative homomorphism since $\ell S\mid S^2$. Even if two allocated factors share a prime, numerator products and denominator products separately divide $W$ by the full allocation condition. Without multiplicities the allocation argument would fail.
* The sumset bound follows by iterated Cauchy–Davenport over $\mathbb F_\ell$. If two nonzero directions $d,e$ differ up to sign, both $d+e$ and $d-e$ would have to be in $\{\pm d,\pm e\}$ for the total to have only five elements. Solving those two conditions simultaneously gives no solution at $\ell\ge7$. At 5 only one summand is present. The exceptional case concerns the allocated choices only. Other factors and other bases can still succeed.
* [The regulator statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L361-L384) gives ranks zero and $\#S_\ell-1$ in the imaginary quadratic case. The [measure statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean#L30-L38) allows the constants to depend on the logarithms and degree. The complex reciprocal-log observation requires joint algebraic independence and is correctly conditional. Neither statement controls a prescribed divisor allocation. No external Lean tree was replayed for this review.

Trial division verifies primality of all four input primes $p,q$, and Euler's criterion gives least nonresidues 19 and 11 at the respective inputs. The first norm quotient is 313974 and $U-38=5121\cdot239$. I enumerated all products of two divisors of each $W$, which give exactly the divisors of $W^2$ by splitting prime exponents.

| $p$ | $W$ | $(c,c',\delta_1)$ | All $r$ with $s\mid4qr+1$ | $W^2/r$ | First fixed Type II witness $(i,r)$ |
|---:|---:|---|---:|---:|---|
| 4771321 | 4991 | $(4,2,2)$ | 529 | 47089 | $(4,326)$ |
| 100962649 | 2294609 | $(1,5,2)$ | 5804011 | 907171 | $(2,76)$ |

In both cases $-1$ is absent from $R(qW)$ and $-p$ is absent from $R(B)$. Uniqueness of $r$ confirms that the second short row needs the complementary divisor.

## A strengthening using all eligible bases

On paper, allow any $h\ge0$ spare factors in place of $(\ell-3)/2$. For $t=-q,-p$ record **all** digits
$$
C_t=\{c\in\mathbb F_\ell:\ t/x\equiv1+Sc\bmod s\text{ for some }x\in R(B)\}.
$$
Let $C$ be the union of both sets and their negatives. An allocated hit occurs exactly when $C\cap D\ne\varnothing$, since the realized translation set $D$ is symmetric. Thus
$$2h+\#C\ge\ell,\qquad C\ne\varnothing$$
suffices. Indeed $\#D\ge\min(\ell,2h+1)$, so $\#C+\#D>\ell$. If the direct target is excluded the hit must be reflected. Each base and translation still refers to the same row. The criterion makes no assumption that all the base digits are realized simultaneously by one ratio.

At $p=55278889\equiv169\bmod840$, take $q=173$, $s=147$, $S=21$, $B=629=17\cdot37$, $F_1=127$, and $W=79883$. Trial division verifies primality of $p,q$ and Euler's criterion gives $\chi_p(q)=-1$. The base $37$ gives digit 2 for $-q$. Bases $629$ and $1/629$ give digits 1 and 4 for $-p$. Thus $\#C=6$. **One spare factor suffices**, whereas the fixed-number test uses two. Its digit is $6\bmod7$, so $629/127$ reaches $-p$. The row has $r=127^2=16129$ and $4qr+1=75927s$. Enumerating the 16 divisors of $qW$ gives no opposite pair, and the four divisors of $B$ do not realize $-p$ as a ratio. There is a fixed Type II witness elsewhere at $(i,r)=(3,15)$.

This deduction and the examples are outside Lean. No supply of a repeated factor of $s$ or of the required allocated ratios was established for every remaining prime.
