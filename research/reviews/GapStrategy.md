# Review of the two forms at five

I recompiled [GapStrategy.lean](../../ESC/GapStrategy.lean) at SHA-256 prefix 0b00d2db71b4. The five public theorems report only propext, Classical.choice and Quot.sound. The [note](../GapStrategy.md) at 43c7ceed2227 distinguishes the checked restrictions from the binary quadratic form argument below.

## Scope and verification

With $m$ increased by four, subtracting the old displacement gives $p-4uaZ+a(b+4u)j$. The expression $-s+a(b+4u)j$ therefore has the right sign even at a jump. This calculation supplies no intermediate value property.

The class-19 restriction uses both $q$ and $3q$ as divisors of the original form, with the extra 3 coming from the factor 6. Complementation leaves exactly the two stated possibilities. If seven divides an exceptional factor, division by seven leaves class 11 instead of 17 or class 13 instead of 11, violating the relevant classification. This includes repeated prime factors. The last statement of coupled requires failure of all solutions for both restrictions at once. Failure of QuickII by itself gives at least the factor-seven side, which depends on the class modulo 840.

For odd primes in $H$ the symbol $(-5/q)$ is positive. The two reduced forms listed in the note give the full pair of proper classes, as the bound on the leading coefficient is $\sqrt{20/3}<3$. In particular the nonprincipal class has order two. Pairing occurrences of odd prime factors represented by this class is legitimate even when the prime repeats. The representations are only required to be integral. The norm-one construction at seven does not need coprimality of the two coordinates.

## A sharper sign test on paper

For $p=r^2+5s^2$, $r,s>0$, let
$$
\lambda=\left(\frac{6}{r+s}\right).
$$
Then **each sign can be determined before factoring its own shifted form**, or even knowing if the other representation exists. With $A=x^2+5y^2$ or $B=z^2+5w^2$ respectively, using nonnegative coordinates,
$$
\chi(ry+sx)=\chi(r)\lambda,\qquad
\chi(rw+sz)=\lambda,\qquad
\chi(r)=(-1)^r.
$$

Indeed $r+s$ is odd, $(r,s)=1$ and $p\equiv6s^2\bmod r+s$, so $\chi(r+s)=\lambda$ by reciprocity. Any odd prime dividing $s$ sees $p\equiv r^2$ and $\chi(2)=1$, giving $\chi(s)=1$. Hence $\chi(1+\eta)=\lambda$. In the note the two calculations $\chi(C)=1$ and $\chi(L)=1$ are independent. The bounds $Y+1\le 2\sqrt A+1<p$ and $0<Z+1\le\sqrt{5p+1}+1<p$ after the allowed sign choice exclude vanishing in the two square identities. Substitution gives the two individual signs. Finally if $r$ is even, $s$ is odd and $p\equiv1\bmod8$ implies $r\equiv2\bmod4$. Since $r\equiv\pm2\bmod5$, its odd part is then $\pm1\bmod5$. Reciprocity against $p\equiv5s^2$ modulo the odd part gives $+1$ for even $r$ and $-1$ for odd $r$.

Thus the factor-seven restriction **alone** supplies a negative candidate for class 289 if $(-1)^r\lambda=-1$, and for class 529 if $\lambda=-1$. The latter case permits even $r$ as well. Choose the representation of $B$ with $z$ even when $r$ is even, or $w$ even when $r$ is odd, using the parity swap at seven. Then $(rw+sz)/2$ is integral, negative in character and below $p/4$. These still require the [norm divisor](../NormDivisor.md).

At $8929\equiv529\bmod840$, take $(r,s,x,y,z,w)=(82,21,38,3,86,3)$. Both signs are negative since $\lambda=(6/103)=-1$. The coordinates give $1044=2^2\cdot3^2\cdot29$ and $2052=2^2\cdot3^3\cdot19$. Both negative prime factors have norm hits, for instance $(d,u,z_{\rm div})=(29,1,3)$ and $(19,7,115)$. This prime has a Type II hit at index 1, so the example tests only the algebra.

## Rechecking the controls

I factored all six displayed forms for the first three primes, enumerated every divisor of the original forms and found no class-19 divisor. Enumerating both short tests gave first indices $10,9,14$, respectively, all in the fixed row. One fixed divisor in each case is $17,2299,59534$ in the same order. At 532249 the two unscaled mixed coordinates $91229,204154$ have positive character. At 4729 and 9769 the unscaled second coordinates are 1882 and 3814, giving the listed values after halving. I confirmed the hit at 4729 and checked all divisors of $9769^2+4\cdot1907=3\cdot7\cdot41\cdot110849$ against the required congruence. There are none. All numerical checks and the sharper sign test are outside Lean.
