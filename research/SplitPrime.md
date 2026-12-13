# A guaranteed splitting prime can miss an entire square class

[Lean](../ESC/SplitPrime.lean) · [Independent review](reviews/SplitPrime.md) · [Reproduction](../scripts/split_prime.py)

For $p$ prime with $p\equiv1\bmod12$, `complete` splits the full Type II question into squarefree $d>0$. In class $d$ we need
$$
i>0,\qquad q\mid p+4di^2,\qquad 4di\mid q+1 .
$$
Writing the divisor of $h^2$ as $i^2d$ with $h=ibd$ gives this from the dual test, and $b=(q+1)/(4di)$ recovers the dual test. A square factor of $d$ can be absorbed into $i$ in the forward direction. The converse absorption can fail because the modulus changes.

## What can be forced

For every prime $p\equiv1\bmod8$, take the least $q\equiv3\bmod4$ for which $-p$ has a square root modulo $q$. Dirichlet's theorem and quadratic reciprocity supply one. A prime factor in class 3 inherits the property, so the least $q$ is prime. Write $p+x^2=qt$ with $2x<q$. If $x$ is even, $t$ is 3 modulo 4. Otherwise $t$ is 6 modulo 8 and $t/2$ is 3 modulo 4. Minimality gives $q\le t$ in either case. Use the even root among $x,q-x$ to get
$$
p+4i^2=qT,\qquad 0<2i<q\le T,\qquad q\equiv T\equiv3\bmod4 .
$$
This supplies the factorization universally. The missing condition is that $4i$ divide $q+1$ or $T+1$.

## Why choosing another root in class 1 need not work

The failure is structural. At the prime **225289**, Lean proves that **no positive square coefficient works at any index**. To certify completeness at $p>12$, $p\equiv1\bmod4$, write $q+1=4dib$, $p+4di^2=qt$. Then $p+t=4div$ and $i+v=bt$. Interchanging $i,v$ if necessary and then ordering the factors permits $3di^2<p$ with the final congruence tested on either factor. The theorem `countertest` applies this equivalence and kernel reduction to class 1. Class 2 succeeds since
$$225289+8\cdot4^2=2591\cdot87,\qquad 32\mid2592.$$

The exploratory script and the review record three class 1 failures among 11,250 inputs selected by four initial exclusions. The other two failures are computational. No general two-class assertion follows. We retain the partition to study interactions between classes and retire the strategy of proving existence in class 1 alone.
