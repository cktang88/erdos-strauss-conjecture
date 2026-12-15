# Program C · Search for a guarantee

[Program](../PROGRAM.md#c-search-for-a-guarantee) · Accepts only gate types G and X.

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| C1 | Exact positivity: compute the numbers of Type I and Type II solutions for every residual prime below $10^6$. Test them for exact relations with $h(-kp)$, $h(-4kp)$ for small $k$ and with representation numbers of small binary and ternary forms. After [B2](B.md#december-14-2026--b2-first-milestone), include non-square composites: coprime counts are positive at every non-square tested and vanish at every odd square by Elsholtz–Tao Prop. 1.6, so a candidate must behave the same way. Dirichlet's class number formula gives that kind of positivity for $L(1,\chi)$ with $\chi$ nonprincipal | Open | No exact relation among the natural candidates |
| C2 | Primality structure: after B2, list the structures available only for primes (splitting in $\mathbb Q(\zeta_{24})$, Gauss and Jacobi sums, factorization in $\mathbb Z[\zeta_{24}]$). For each, state whether it yields a fully factored integer with a divisor in the exact class required by (D) | **Killed December 14** by [B2](B.md#december-14-2026--b2-first-milestone): below $10^7$ every non-square composite has a coprime Type I or II hit | B2 shows composites behave like primes, or every candidate only gives signs |
| C3 | Forms correspondence: find a correspondence in which the congruence $x\equiv z-1\pmod{2z}$ of the [forms picture](#december-14-2026--c3-set-up) becomes an inequality, so that reduction theory or a pigeonhole argument forces a solution at every prime. Paper mathematics, no tables. Long shot | Open | Every candidate correspondence still leaves a congruence whose modulus depends on the solution (type D) |

## Log

Append one entry per round: date, milestone, gate sentence, gate type, outcome, reviewer.

### December 14, 2026 · C3 set-up

*Gate:* if a correspondence turns the congruence into an inequality, nothing is left, since every class of forms has a reduced representative. Type G.

**The forms picture (paper, elementary).** The first QuickII test with $r=a^2$ asks for $t\mid p+4a^2$ with $t\equiv-1\pmod{4a}$; then $a\mid i=(t+1)/4$ and $4/p=1/(pi)+1/y_1+1/z_1$ with $y_1=(pi+a^2)/t$, $z_1=(pi+p^2i^2/a^2)/t$. Write $p+4a^2=XY$ with $X=t$ and put $z=2a$, $x=X-z$, $y=Y-z$. Then
$$p=xy+yz+zx,\qquad z\text{ even},\qquad x\equiv z-1\pmod{2z}.$$
Conversely every such representation with $x,y\ge1$ gives a hit. The hits with $Y\le2a$ have $y<0$ and are not covered. With $(A,B,C)=(x+z,z,y+z)$, representations as $xy+yz+zx$ are binary quadratic forms $Au^2+2Buv+Cv^2$ with $AC-B^2=p$. This is the classical route to counting representations as $xy+yz+zx$, whose number is governed by class numbers of discriminant $-4p$, of size about $\sqrt p$.

*Computation:* [xy_forms.py](../scripts/xy_forms.py) enumerates all such representations for $p\equiv1\bmod4$ below 20,000 and converts each to an exact triple: 7,131 representations, all exact.

**Where it stops.** Reduction theory gives inequalities such as $|2B|\le A\le C$, and genus theory and level structure handle congruences with a **fixed** modulus. Those give the Mordell residue classes and the [sign lemma](../research/HardPrimes.md). The required congruence has modulus $2z$, which depends on the solution itself. This is (D) in its sharpest form. Only a polylogarithmic share of the roughly class-number many representations satisfies it, consistent with fact 3. A guarantee needs a different correspondence in which this condition becomes an inequality, as in the proofs of Fermat's two-square theorem and of the results on $xy+yz+zx$. Whether one exists is unknown.

*Novelty:* not checked. *Reviewer:* not yet reviewed; the algebra is checked exactly by the script.

### December 15, 2026 · C3, testing family 385

**Gate sentence (G).** If failure of all Type II choices forces a primitive Beal equation, a forbidden progression of powerful integers, or a contradiction to a height inequality of family 385 at the given prime, no further choice of a divisor is needed.

**Expected outcome.** Try to replace the condition on the middle coefficient of the form by a height or gap inequality with explicit hypotheses. Check the exact statements and the exceptional cases first. **Kill criterion.** Reject the proposed transfer if it needs unproved perfect powers, large repeated prime factors, or a divisibility condition with a variable modulus. A result that only supplies simple prime factors fails this criterion.

**Outcome.** The direct family 385 transfers failed. C3 stays open. There is no new Lean theorem or claim of an Erdős–Straus solution here. The [six independent reviews](../research/reviews/Family385.md) concern the arguments below.

**Correction to the set-up.** The construction above gives Type **II**. With $B=2a$ and $x,y\ge1$, $p=xy+B(x+y)>B$. Thus $p\nmid a$ and $p\nmid t$ since $t\mid p+4a^2$. In the displayed triple exactly $pi$ and $z_1$ are divisible by $p$. Here $a\mid i$ ensures $t z_1=p(i+p(i/a)^2)$. This is a sufficient family. It does not exhaust Type II.

#### The obstruction to applying Beal

[OpenAI's Lean proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Main.lean#L31-L44) concludes that the bases of a positive sum of three powers of exponents at least three share a prime. For $p+U=V$ with $p\nmid U$, the orders at $p$ are $(1,0,0)$. This applies to $U=B^2$ and more generally to $U=4r$ in the first QuickII test since $r\mid i^2$ and $i<p$. After any common rational scaling that makes the terms integral, these orders become $(k+1,k,k)$ for $k\ge0$. A power of exponent at least three at the first position forces $k\ge2$. The common prime in Beal's conclusion is already present. Dividing by any term to apply signed rational Catalan leaves an order $1$ or $-1$, impossible for a rational power of exponent at least two. The [reciprocal variant](https://github.com/michielkosters/lean/blob/64b3b05ab7caa95a559dd23f83fa30646ab66f2e/TensorConsequences/ReciprocalBealAndQuadratics.lean#L261-L265) fails for the same reason. In $1/(pV)+1/(UV)=1/(pU)$ the denominator orders are $(1,0,1)$ and the right side requires a power.

The [intermediate Lean bounds](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/RationalBounds.lean#L14-L25) also require high multiplicities in all three terms. In the [manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L135-L165) “order three” means valuation three. Even copying the published low-order loss allowance into the short case $B^2<p$ does not suffice. Write $H=\log(p+B^2)<2\log p$. The [zero-weight allowance](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2084-L2090) for the term $-p$ costs $(.04202+5/26)\log p>.11716H$ against a [leading surplus](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3247-L3274) below $.0221H$ even before other costs. This compares the published estimates only. The allowance is an upper bound on loss. The repunit theorem itself has different hypotheses.

#### Why direct matrix comparison cannot detect the condition

For the [simultaneous comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L265) at distance one, let $T$ be a nonzero integer matrix of rank $r$ with nonzero Smith factors $d_j$. Its geometric value is $\log r$ and its local value at $\ell$ is $\log\sum_j|d_j|_\ell^\lambda$. By AM–GM,
$$
\sum_\ell\left(\log r-\log\sum_j |d_j|_\ell^\lambda\right)
 \le\frac\lambda r\log\prod_j d_j
 \le\lambda\log\|T\|_{\rm F}-\frac{\lambda}{2}\log r.
$$
Indeed the Smith product divides each nonzero maximal minor. Its absolute determinant is at most $(\|T\|_{\rm F}/\sqrt r)^r$ by AM–GM on the minor's squared singular values. Hence the raw matrix comparison always has at least $(\lambda/2)\log 2$ to spare for a rank-two form. The argument also applies at any positive distance by rescaling.

More decisively, at **each hard prime** there are two reduced forms with exactly the same local values at every prime and scale and identical archimedean singular values. Only one admits the required congruence. Write $(A,B,C)$ for the symmetric matrix with diagonal $A,C$ and off-diagonal $B$.

| Determinant | $2B\mid A+1$ | Neither diagonal works |
|---:|---:|---:|
| 8803369 | (2171, 6, 4055) | (2363, 570, 3863) |
| 1001547692209 | (636607, 2, 1573259) | (1027415, 461866, 1182451) |
| 100001296903369 | (3215983, 4, 31095095) | (3285143, 1386844, 31025935) |
| 6207601 (composite) | (1415, 2, 4387) | (1475, 418, 4327) |

[Exact checks](../scripts/xy_forms.py) give the same trace and determinant within each pair, $0<2B\le A\le C$, and Smith factors $(1,\det T)$. Thus these data cannot decide the condition on an individual form. This does not preclude a theorem forcing **some** form to work, or a different tensor encoding divisibility before any basis changes.

#### The powerful-progression route fails on a whole window

**Paper result.** Infinitely many primes $Q\equiv1\bmod840$ give $N=Q^2=4M+1$ with both QuickII tests failing throughout $1\le i,\ 3i^2\le M$, yet **no powerful integer** in
$$
(N,N+2Q/\sqrt3].
$$
This includes every $4(M+i)$ in the range. Hence no $M+i$ is powerful either, since multiplying a powerful integer by 4 preserves that property. This rules out deriving the hypotheses of [the progression theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex) on these shifts from the residual congruences and both bounded failures alone. The inputs here are **squares**, so a proof making essential use of nonsquareness or primality is still possible. The window does not cover all $N+4r$ with $r\mid i^2$.

For $t=4i-1$ we have $t<2Q$ and $t\equiv3\bmod4$, hence $Q\nmid t$. For $x=i,M+i$ respectively, $4x=t+u^2$ with $u=1,Q$. Thus $(x,t)=1$. If an odd prime $\ell$ divides $x$, then $\ell\nmid u$ and reciprocity gives $(\ell/t)=(-t/\ell)=1$, using Jacobi symbols. If $2\mid x$ then $t\equiv7\bmod8$, giving the same sign for 2. Every divisor of $x^2$ has sign $+1$, whereas $-N/4$ and $-(M+i)$ have sign $-1$ modulo $t$.

To prove the gap assertion, weight primes $Q\le T$ in the given progression by $\log Q$ and put $L=\log T$. A powerful integer is $a^2b^3$ for some positive $a$ and squarefree $b$, by separating primes of odd valuation. In our interval,
$$
Q<ab^{3/2}<Q+1/\sqrt3 .
$$
Thus $b\ge2$ and the fractional part of $Q/b^{3/2}$ belongs to $(1-1/(\sqrt3 b^{3/2}),1)$. For $b>L^4$ each $a\le 2T/b^{3/2}$ permits at most one integer $Q$, so these pairs contribute weight $O(T/L)$ in total.

For each squarefree $2\le b\le L^4$ the weighted mass in that fractional interval equals its length times the total weight plus $O(T/L^8)$, uniformly. Indeed apply the Erdős–Turán discrepancy inequality with cutoff $\lfloor L^8\rfloor$ and use additive characters to impose the progression. For $1\le h\le L^8$, $0\le j<840$ and $\theta=h/b^{3/2}+j/840$, we have
$$
\left|\sum_{n\le T}\Lambda(n)e^{2\pi i\theta n}\right|\ll T/L^{12}.
$$
Otherwise [Tao, Proposition 18](https://terrytao.wordpress.com/2015/03/30/254a-notes-8-the-hardy-littlewood-circle-method-and-vinogradovs-theorem/) with $\delta=L^{-12}$ gives integers $1\le q\le L^{O(1)}$ and $m$ with $|q\theta-m|\le L^{O(1)}/T$ for large $T$. Put $k=840m-jq$. Multiplication by $840b^{3/2}$ and the conjugate factor gives
$$
0<|(840hq)^2-b^3 k^2|\ll L^{O(1)}/T,
$$
impossible since $b^3$ is nonsquare. Removing higher prime powers costs $O(\sqrt T L^2)$ and summing the Fourier errors with weights $1/h$ gives the claimed discrepancy bound.

The errors over small $b$ sum to $o(T)$. The total weight is asymptotic to $T/\varphi(840)$ by the prime number theorem in arithmetic progressions. Even summing the interval lengths over **all** integers $b\ge2$ gives at most
$$
\frac{2^{-3/2}+3^{-3/2}+\int_3^\infty x^{-3/2}\,dx}{\sqrt3}<1.
$$
This leaves positive weight for arbitrarily large $Q$. The proof is independent of family 385. The [finite replay](../scripts/xy_forms.py) checks $Q=2521$, all 727 indices and the interval of length 2911 in integers.

**Decision.** Retire the direct Beal, fixed power, unmarked matrix comparison and shifted powerful-progression proposals. To reopen this route, specify which consequence of simultaneous failure gives new local information that distinguishes the passing and failing forms, and why that consequence cannot hold in the square examples. No general C3 correspondence was found.
