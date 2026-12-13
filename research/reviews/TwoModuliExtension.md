# Independent review of the quadratic norm extension

**Pass as a paper argument.** I checked [the extension](TwoModuli.md) at SHA-256 prefix `c8a146545812` against [the original proof](../TwoModuli.md) at `39cb49e1d88e` and the hypothesis list of [lift_pair](../../ESC/TwoModuli.lean). The ranges are strict. Fixed $C>0$ and $0\le\delta<1/3$ allow exclusion of either root with no cofactor condition. Fixed $C>0$ and $0\le\delta<1/2$ allow exclusion of actual lifts $m\ell\mid p+4r$. A two-modulus witness with both cofactors in range contains an actual lift by primality of $\ell$ and the two coprimality assumptions. The second range alone gives no exclusion of a single opposite root.

## Algebra and uniformity

For $P<p\le2P$ and $4P\le X<\ell\le2X$, the relation $4abd=m\ell+1$ gives $(4a^2d)(176b^2d)\equiv44\bmod\ell$. Since $4a^2d\equiv-\varepsilon p$ and $p^2\equiv-44$, the second factor is $\varepsilon p\bmod\ell$. Thus $A,B$ are integers. Their numerators are nonzero by oddness of $p$, and larger than $-\ell$, so both are positive.

With $D=AB-44m^2$, expansion gives
$$
D\ell^2+\varepsilon(A-B)\ell p-88m\ell-p^2=44.
$$
If $D=0$ this implies $p\mid88m+w$, impossible since $\ell>2p$, $w=(p^2+44)/\ell\le p/2+o(1)$ and $m=o(P)$ uniformly. Also $AB\ll m^2$ because each corrected factor is at least half its uncorrected value. Hence $0<|D|\ll m^2P/X$. The count of possible deviations has no additive constant even when the interval is shorter than one. For actual lifts, $m\mid A$ gives $m\mid D$.

Substituting $\Delta=(A-B)^2+4D$ into the proposed norm difference gives
$$
4\Delta(D\ell^2+\varepsilon(A-B)\ell p-88m\ell-p^2)+176^2m^2
=176(A+B)^2.
$$
For fixed $A,B,m,\varepsilon$, the map to $(x,y)$ is injective since $176$ is nonsquare and $m>0$, so $\Delta\ne0$. In the nonsquare case working in the full ring of integers avoids any squarefree discriminant restriction. Each prime power $v^e\parallel N$ gives at most $e+1$ choices of ideal factors even at ramified or inert primes. There is no dependence on the class number. For a real field the ordered logarithms of absolute values of distinct generators of the same ideal, modulo sign, are separated by at least $\log((3+\sqrt5)/2)$ since the quotient has norm $+1$ and integral trace. Their range is $O(\log P)$ because both conjugates have polynomial upper bounds and product $N\ge1$. For imaginary fields the six-unit bound applies. Integer factorization handles positive square $\Delta$. This gives the required uniform bound as the field varies.

## Counting primes

The large-label dyadic estimates have a strictly negative power of $X$ multiplying $P^{1+o(1)}$ in each claimed range. There are only $O(\log P)$ such blocks since $\ell\le4P^2+44$. For $\sqrt P<\ell\le4P$, the common label count gives the two endpoint bounds in the extension by geometric summation. No extra cofactor count is needed here.

At fixed $\ell>11$ in the single-root label set, both roots are units, distinct and exhausted by the two signs of one admissible $4r$. Hence their removal has exact proportion $2/(\ell-1)$ in any fixed reduced progression modulo 9240. These finite proportions multiply by CRT. For actual lifts, a finite cutoff also defines a finite union of congruences, possibly dependent through the cofactors. Avoiding both roots still supplies a lower bound. Brun–Titchmarsh in the original progression handles both variants for $Y<\ell\le\sqrt P$ since $\log(P/(9240\ell))\gg\log P$ eventually. The convergent reciprocal tail tends to zero after the $P$ limit. Thus the densities asserted in the extension exist, with a positive lower bound in the specified ambient progressions. This gives no density claim within a norm miss or under the early offset filters.

## A further paper refinement near the endpoints

The same conclusions hold for all positive cofactors up to
$$
m\le C\ell^{1/k}\exp\!\left(-K\frac{\log\ell}{\log\log\ell}\right),
\qquad K>\frac{2\log 3}{k^2},
$$
with $k=3$ for either root and $k=2$ for actual lifts. This still leaves the endpoint powers themselves open.

Write $T=\log X/\log\log X$, and majorize the allowed cofactors on a dyadic block by $M\ll_C X^{1/k}\exp(-KT)$, rounding up if needed. Then $M=o(P)$ on the large blocks and $M=o(\sqrt X)$. The original label count through $4P$ still suffices. Its bound $O((M+1)\sqrt X\log X)$ has summable reciprocal mass over dyadic blocks. On $\sqrt P< X\le4P$ its product with $O(P/X+1)$ saves more than any fixed logarithmic power of $P$ over the trivial bound $P$.

On large blocks the triple count can avoid the individual divisor bound for $AB$.

* Actual lifts. Write $(A/m)B=44m+z$ with $0<|z|\ll MP/X$. For each $z$, sum $\tau(44m+z)$ over the positive products with $m\le M$. The arguments are distinct and $O(M)$, costing $O(M\log(2M))$. Thus the total is $\ll M^2(P/X)\log(2M)$.
* Either root. Write $AB=44m^2+z$ with $0<|z|\le H\ll M^2P/X$. The sum of $\tau(44m^2+z)$ over all $m\le M$ and these $z$ with positive product costs $\ll HM\log^2(2M)$. To see this, count divisors $r\le cM$ and double for a sufficiently large absolute $c$. The congruence $44m^2+z\equiv0\bmod r$ has $O(\tau(r)\sqrt{\gcd(r,z)})$ roots. First divide by $\gcd(44,r)$ if it divides $z$, costing at most 44 lifts. At a prime power $v^e$ a zero target has $v^{\lfloor e/2\rfloor}$ square roots. A target of valuation $2h<e$ gives at most $2v^h$ roots for odd $v$ and $4v^h$ for $v=2$, and odd valuations below $e$ are impossible. Multiplying proves the bound. For each root there are $O(M/r)$ indices. Finally
$$
\sum_{r\le cM}\frac{\tau(r)}r\sum_{0<|z|\le H}\sqrt{\gcd(r,z)}
\ll H\sum_{g\le cM}\frac{\tau(g)}{g^{3/2}}\sum_{j\le cM/g}\frac{\tau(j)}j
\ll H\log^2(2M),
$$
using $\sqrt{\gcd(r,z)}\le\sum_{g\mid r,\,g\mid z}\sqrt g$. Both counts retain the strict exclusion of zero deviation.

For each triple the norm argument costs $O(\tau(176(A+B)^2)\log P)$. Since $A+B\ll M^2$, primes up to $\log X/(\log\log X)^3$ contribute $o(T)$ to $\log\tau((A+B)^2)$ even by bounding their count by the cutoff. Larger primes have total multiplicity in $A+B$ at most $(2/k+o(1))T$, and $2e+1\le3^e$ at exponent $e$. The cost per triple is therefore at most $\exp((2\log 3/k+o(1))T)$. Summing on a large block gives
$$
\ll P\exp\big((-kK+2\log 3/k+o(1))T\big).
$$
The strict threshold on $K$ makes the tail negligible compared with $P/\log P$, as required.
