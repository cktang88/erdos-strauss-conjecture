# A second nonresidue from two quadratic forms

[Lean proof](../ESC/VariableForm.lean) · [Finite check](../scripts/variable_form.py)

At any Mordell prime $p$ choose a prime $q<p$ with $q\equiv1\bmod4$ and $(q/p)=-1$. Then **there is a prime $r\ne q$ with**
$$
11\le r\le\sqrt{pq},\qquad (r/p)=(r/q)=-1.
$$
If $16q<p$, then $4r<p$, so $r$ is an admissible new coefficient at index 1. This is pointwise in the supplied seed $q$. The result does not require a particular class of $p$ modulo 5. It does require a split seed, which is an additional assumption.

## Why the scale matters

[VariableForm.block](../ESC/VariableForm.lean) rules out a direct source of coefficients at every square scale. If $pa^2=x^2+y^2$, any odd $d\mid y$ coprime to $a$ has $(d/p)\ne-1$. Indeed reciprocity gives $(p/d)=(d/p)$, while $(p/d)(a/d)^2=(x/d)^2\ge0$ in Jacobi notation. This also rules out using $d$ as a Type II modulus with $d\mid p+4ci^2$ and $4ci\mid d+1$, by [GlobalII.rescue_negative](../ESC/GlobalII.lean). Interchanging $x,y$ gives the same obstruction. In particular neither coordinate of $p=x^2+y^2$ can give an odd negative divisor.

To change the sign, use Fermat's theorem twice. Write $p=x^2+y^2$, $q=a^2+b^2$ with $x\ge y>0$ and $a\ge b>0$. Then
$$
D=ax-by,\quad E=ax+by,\qquad DE=qx^2-pb^2.
$$
The product has character $-1$ at $p$, so some negative prime $r$ divides one coordinate. We cannot have $r=q$ since that would imply $q\mid pb^2$. The identities
$$
pq=D^2+(ay+bx)^2=E^2+(ay-bx)^2
$$
give the size bound and make $pq$ square modulo $r$. Thus $(q/r)=-1$ by the transfer lemma and $(r/q)=-1$ by reciprocity. The condition $r\ge11$ uses the small-symbol exclusions for the six Mordell classes. The theorem **linked** also records $b^2p\equiv qx^2\bmod r$. All five public Lean proofs checked with only propext, Classical.choice and Quot.sound.

On paper, the perpendicular pair $ay+bx,|ay-bx|$ has the same negative product character, since $-1$ is a square at $p$. A negative prime common to both products must divide $a^2-b^2$, by adding the two congruences $a^2x^2\equiv b^2y^2$ and $a^2y^2\equiv b^2x^2$. Thus if $q$ is also the least negative prime, the two primes must be distinct because $0<a^2-b^2<q$.

## Can the new primes force a solution?

The script uses the same four early filters as [the safe-prime survey](SafePrime.md). For each input below $10^7$ take the **least prime** $q\equiv1\bmod4$ negative at $p$. Include all negative prime factors of both pairs. Test the [norm criterion](../ESC/NormDivisor.lean) for every $u>0$ with $4du<p$, stopping at the first witness for each coefficient. [NormSwitch.short](../ESC/NormSwitch.lean) permits testing just $s<p$. For misses, enlarge the search to all admissible negative divisors of
$$
P=qDE(ay+bx)|ay-bx|.
$$
This last step allows recombining all available factors with their actual multiplicities.

| $p\bmod5$ | Inputs | Mixed prime hit | Miss even with $q$ | Miss after all divisors of $P$ |
|---|---:|---:|---:|---:|
| 1 | 939 | 577 | 25 | 3 |
| 4 | 793 | 457 | 27 | 4 |

In this finite cohort both pairs together always supplied at least two distinct negative primes. Even allowing **unbounded multiplicities** on the prime support of $P$ left all seven failures. These numerical results can be reproduced with Python and SymPy via the script.

For example at $p=427249=620^2+207^2$, the first split negative prime is $17=4^2+1$. Here $P=2^7\cdot13\cdot17\cdot181\cdot2273\cdot2687$. All 66 negative coefficients $d<p/4$ built from these primes fail at every admissible $u$. The Type II tests succeed at index 5 with divisor 1, so this failure concerns the mechanism on early survivors. It gives no counterexample under Core. A continuation needs information outside this factor support, such as another seed or the simultaneous failure of the Type II tests.

## Sources checked

The December 12 Chicago scan included [pasky's Gaussian factorization discussion](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/z26_gaussian_aurifeuille.md), [its square windows](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/s7_gaussian_square_windows.md), [Mballa's Lean equivalence](https://github.com/PhilemonMballa/erdos-straus-parametric-lean4/blob/2f420337630eaf6ac1f6b17277810f403b1d00e6/QuadraticEquivalence.lean), [Adeel's latest Lean tree](https://github.com/Adeel-19U/erdos-straus-lean/tree/96a87d157bf4c1a1a8829b208c39512ec53f5775), [the finite GPU sieve](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_colab_gpu_sieve.ipynb) and the [exceptional-set estimate](https://arxiv.org/abs/2611.14167). The procedure here changes scale from $p$ to $pq$ and factors mixed coordinates. The Lean proof uses the local sign lemmas and mathlib's Fermat theorem on sums of two squares.
