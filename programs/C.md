# Program C · Search for a guarantee

[Program](../PROGRAM.md#c-search-for-a-guarantee) · Accepts only gate types G and X.

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| C1 | Exact positivity: compute the numbers of Type I and Type II solutions for every residual prime below $10^6$. Test them for exact relations with $h(-kp)$, $h(-4kp)$ for small $k$ and with representation numbers of small binary and ternary forms. After [B2](B.md#december-14-2026--b2-first-milestone), include non-square composites: coprime counts are positive at every non-square tested and vanish at every odd square by Elsholtz–Tao Prop. 1.6, so a candidate must behave the same way. Dirichlet's class number formula gives that kind of positivity for $L(1,\chi)$ with $\chi$ nonprincipal | Open. [Orbit test proved](#december-31-2026--c1-exact-positivity-from-sign-changes-on-an-orbit) | No exact relation among the natural candidates |
| C2 | Primality structure: after B2, list the structures available only for primes (splitting in $\mathbb Q(\zeta_{24})$, Gauss and Jacobi sums, factorization in $\mathbb Z[\zeta_{24}]$). For each, state whether it yields a fully factored integer with a divisor in the exact class required by (D) | **Killed December 14** by [B2](B.md#december-14-2026--b2-first-milestone): below $10^7$ every non-square composite has a coprime Type I or II hit | B2 shows composites behave like primes, or every candidate only gives signs |
| C3 | Forms correspondence: find a correspondence in which the congruence $x\equiv z-1\pmod{2z}$ of the [forms picture](#december-14-2026--c3-set-up) becomes an inequality, so that reduction theory or a pigeonhole argument forces a solution at every prime. Paper mathematics, no tables. Long shot | Open. [Norm inequality proved](#december-31-2026--c3-moving-type-i-norm) | Every candidate correspondence still leaves a congruence whose modulus depends on the solution (type D) |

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

### December 31, 2026 · C1, exact positivity from sign changes on an orbit

**Gate (X/G).** At a given input, full Type II failure fixes the relative signs of two independent sets of divisor ratios wherever their projections modulo sign overlap. If that overlap contains a full orbit with a sign reversal on return, a positive count of Type I completions at that row should follow by identity. What remains globally is to find such overlap or another source of positive mass at inputs outside the guaranteed family.

**Expected outcome.** Use the actual characters of the unit group, keeping the signs at every position. Count ordered divisions with the indicated independent factor budgets, with multiplicity and both orientations. Show positivity by a parity identity, derive an input-driven infinite family with growing offsets, and test it on the hard primes. Compare with the earlier single-support density and orbit criteria. **Kill criterion.** Stop if the overlap hypothesis already tests for a divisor in either target class, if it only yields quadratic signs, or if every proposed family is a finite menu of residue classes. This is a separate C1 test from the class-number comparison.

#### An odd cycle forces exact positivity in an Erdős–Straus row

Paper proof · [Lean certificate](../ESC/OddCycle.lean) · [Replay](../scripts/phase.py) · [Independent review](../research/reviews/Dec31Positive.md)

##### Pointwise theorem

Let $p\equiv1\bmod4$ be prime, $3\le q<p$, $q\equiv3\bmod4$, $x=(p+q)/4$ and $g=-p\bmod q$. Put $G=(\mathbb Z/q)^\times$ and $H=G/\{1,-1\}$. A bar denotes projection to $H$. For $L\mid x$ use the ratio set
$$
 R(L)=\{a/b\bmod q:a,b\mid L\}=\{L/c\bmod q:c\mid L^2\}.
$$
All denominators are units since $4x=p+q$. At each prime power $\ell^e\parallel L$ the allowed exponents in a ratio are exactly $-e,\ldots,e$.

Suppose $AB\mid x$, $g$ has odd order $d$, and $\overline{R(A)}$ and $\overline{R(B)}$ both contain one and the same coset of $\langle\bar g\rangle$. Then **at least one of the two exact targets** $-1,g$ lies in $R(x)$. If the direct Type II target $-1$ is absent, an odd positive number of the reflected comparisons specified below give Type I. Only the direct target at this one row is excluded in the second assertion. The [repo transfer](../ESC/Transfer.lean) also makes it applicable under the stronger global Type II exclusion.

Here is a sufficient condition requiring no target search and no choice of signs. For $d=3^k$, require, for each $1\le j\le k$, **two prime occurrences in $x$ whose projections belong to $\langle\bar g\rangle$ and have order exactly $3^j$**. For a prime $q$ checking the order suffices, by cyclicity. Allocate one occurrence to $A$ and the other to $B$ at each level. In each list the signed choices $-1,0,1$ give all $d$ elements of $\langle\bar g\rangle$ exactly once. Indeed the largest-order element hits the three cosets of the subgroup of order $3^{k-1}$, and the lower choices fill that subgroup by induction. The orders can be tested by powering in the quotient, without solving for the exponents of the factors. The family proved below has unbounded $k$ and includes examples where every occurrence is needed.

##### Exact count and phases

For each $j\bmod d$ take actual lifts $a_j\in R(A)$ and $b_j\in R(B)$ of $\bar u\,\bar g^j$ on the common coset. For a fixed lift $u\in G$ write $a_j=\alpha_j u g^j$ and $b_j=\beta_j u g^j$ with $\alpha_j,\beta_j\in\{1,-1\}$. Use one comparison per index per target, retaining repetitions. The counts below include orientations and may repeat the same triple. Their exact character formulas are
$$
 D=\frac1{|G|}\sum_j\sum_{\chi\in\widehat G}\chi(-a_j/b_j)
   =\sum_j\frac{1-\alpha_j\beta_j}{2},\qquad
 I=\frac1{|G|}\sum_j\sum_{\chi\in\widehat G}\chi(a_{j+1}/(g b_j))
   =\sum_j\frac{1+\alpha_{j+1}\beta_j}{2},
$$
where the second sum retains the translation by $g$. Both arguments are in $\{1,-1\}$, so character orthogonality gives the equalities. Multiplying the signs yields
$$
 (-1)^{D+I}=\prod_j(\alpha_j\beta_j)(-\alpha_{j+1}\beta_j)=(-1)^d=-1.
$$
Thus $D+I$ is odd and positive. Every tested ratio belongs to $R(x)$ because the factor budgets multiply to a divisor of $x$. If $D=0$, the lifted signs agree at the same index and cannot alternate around an odd cycle. No character estimate or equidistribution is needed. For the two complete ternary lists above, every ratio made from those lists with the indicated projected target occurs in the count, with the multiplicity of its signed choices.

**Decoding.** A hit has the form $x/c=-1$ or $x/c=-p$ modulo $q$ with $c\mid x^2$. Set $e=x^2/c$. For $-1$ use
$$
 (x,y,z)=\left(x,\frac{p(x+c)}q,\frac{p(x+e)}q\right).
$$
For $-p$ use
$$
 (x,y,z)=\left(x,\frac{px+p^2c}q,\frac{px+e}q\right).
$$
The congruences give integrality of both fractions in either case since $ce=x^2$ and $x,c,p$ are units. Both triples satisfy $(qy-px)(qz-px)=p^2x^2$, hence $4/p=1/x+1/y+1/z$. The first has two denominators divisible by $p$. The second has only $y$ divisible by $p$, because $x<p$ and $p\nmid e$. The reflected test is $4c\equiv-1\bmod q$ since $p\equiv4x\bmod q$.

For any integer $p\equiv1\bmod4$ coprime to $q$, the same identities give a solution. The proof of the prime Type I/II distinction then needs the stated coprimalities with $p$. They follow when $(p,q)=1$.

**Formal scope.** [OddCycle.lean](../ESC/OddCycle.lean) proves the parity identity for any permutation of an odd finite set. Given actual divisor pairs with the stated budgets, labels advancing by $-p$ and signed modular equalities, `ESC.OddCycle.atOffset` obtains a positive three-term solution with the prescribed first denominator. The supply of labels, the walk generalization and the sieve arguments are on paper.

**Overlap with prior work.** In the two-occurrences subcase the existence conclusion alone also follows from [ComponentsPeriods](../research/ComponentsPeriods.md#a-sufficient-condition-for-the-missing-divisor). In that note take multiplier parameter 1, $W=x$, translations $-1,-p$ and relation $(0,d)$. At each level the two ordinary divisor choices project onto all three cosets because $\{0,1\}+\{0,\pm1\}=\mathbb F_3$ for either sign. Induction gives at least $d$ occupied classes in an orbit of size $2d$, exceeding the threshold $d-1$. See also [SharedLabel](../research/SharedLabel.md) for a related cycle test with Jacobi labels. The results here give the parity of actual comparisons, handle common projected ratio cosets with separate budgets, and prove sharpness in a family where the unique reflected hit uses every selected factor. No priority claim is intended.

##### Smaller supports

A useful generalization allows $ABC\mid x$. Take vertices on two sides labeled by chosen lifts $a\in R(A)$ and $b\in R(B)$ of projected classes, one lift per vertex. Put an edge labeled $(t,v)$ with $t\in\{-1,g\}$ and $v\in R(C)$ whenever
$$
 \bar a\bar v=\bar t\bar b.
$$
For a closed even walk of length $2s$, including a parallel-edge pair, take the alternating product
$$
 \prod_{j=1}^{2s} (v_j/t_j)^{(-1)^j}.
$$
If this equals $-1$, there are an odd number of exact hits along the walk. Indeed $z_j=a_jv_j/(b_jt_j)$ is a sign. The alternating product of the $z_j$ equals the displayed product because the vertex terms cancel. Inverting a sign preserves it. Thus an odd number of the $z_j$ are negative and an odd number are positive. A positive sign is precisely a hit, with indicator $|G|^{-1}\sum_\chi\chi(z_j)$. The product criterion is independent of the lifts. Each successful ratio $a_jv_j/b_j$ belongs to $R(x)$, with no reuse across a single comparison. If a particular projected label occurs with both signs, either lift can be used consistently throughout the walk.

The orbit theorem uses $C=1$ and a cycle alternating between direct and reflected edges. The more general criterion can exploit a small part of either support. The finite replay uses the graph version as a diagnostic. The following infinitude proof uses only the elementary order condition.

##### Infinitely many inputs requiring all the chosen factors

Fix any positive integer $M$ and any $k\ge6$. Let $d=3^k$. For all sufficiently large $P$ there are
$$
 \gg_{M,k}\frac{P}{(\log P)^{2k+3}}
$$
primes $P<p\le2P$ with $p\equiv1\bmod\operatorname{lcm}(8,M)$, and a prime $q\equiv3\bmod 8$ between $\frac12\log p$ and $2\log p$, with the following properties.

* The pointwise order condition holds, $g=-p\bmod q$ has order $d$, and $x$ is coprime to $M$.
* At $i=(q+1)/4$ both short Type II tests fail, including the test on $i^2$. This is in the range $3i^2\le(p-1)/4$.
* There is exactly one divisor $c\mid x^2$ with $4c\equiv-1\bmod q$. The ratio $x/c$ in lowest terms uses all $2k$ selected prime occurrences with nonzero exponent. In particular no smaller number of prime occurrences in a ratio suffices on this row.

The inputs may lie in the unit square class $1$ modulo any prescribed modulus, including $840$. The argument does not assert simultaneous failure on all other rows. This is a specified-row theorem, with a guarantee that can be tested on $p$ by taking prime offsets in the displayed interval and checking orders of individual factors. The sieve below proves that the sufficient condition occurs. The pointwise implication above does not depend on the sieve.

###### Selecting an offset where the dual test misses

Put $L=\log P$, $J=\operatorname{lcm}(8,M)$ and let $J_o$ be its odd part. Choose a prime $L<q<2L$ with
$$
 q\equiv3\bmod8,\qquad q\equiv1\bmod\operatorname{lcm}(J_o,d),
 \qquad i=(q+1)/4\text{ free of primes below }L^{1/6}.
$$
For clarity, apply the dimension-one lower linear sieve to these primes with the first two congruences and sift $i$. The modulus $F=8\operatorname{lcm}(J_o,d)$ is fixed. Its prime factors cannot divide $i$. At every other prime $\ell$ the local density is $1/(\ell-1)$. At level $L^{2/5}$ the sum of absolute progression errors is $O_A(L/\log^A L)$ by Bombieri–Vinogradov, since the moduli are $F b$ for squarefree $b$ coprime to $F$ and one reduced class is used. The sieve parameter is $12/5>2$ and the main lower bound is $\gg_{M,k} L/\log^2 L$. Thus such a prime exists.

Since $i<L$, it has at most five prime factors with multiplicity. Hence $\tau(i^2)\le3^5=243$. There are $\varphi(d)\ge486$ elements of order $d$ modulo $q$. Fix one, $g$, outside $\{4r\bmod q:r\mid i^2\}$. Imposing $p\equiv-g\bmod q$ ensures $q\nmid p+4r$ for all such $r$. Also $4\notin\pm\langle g\rangle$ for all sufficiently large $P$ since otherwise $q$ divides the fixed integer $4^{2d}-1$.

###### Two lists and a rough cofactor

Set $\alpha=1/(1000k)$, $\delta=1/20$. Choose a pair of distinct primes in $[P^\alpha,P^{2\alpha}]$ in each of the $k$ classes $-g^{3^j}$ modulo $q$ for $0\le j<k$. Denote their product by $U$. Then
$$
 U\le P^{4k\alpha},\qquad U\equiv g^{2(1+3+\cdots+3^{k-1})}=g^{-1}\pmod q,\qquad
 \sum_U\frac1U\asymp_k q^{-2k}.
$$
Indeed Siegel–Walfisz and partial summation give reciprocal sum $(\log2+o(1))/\varphi(q)$ in each class, uniformly because $q\asymp\log P$. Repeated primes in a pair cost $O(P^{-\alpha})$ before summing over the other pairs. The classes are distinct. Each unordered choice is counted once.

Count primes $P<p\le2P$ subject to
$$
 p\equiv1\bmod J,\qquad p\equiv-g\bmod q,\qquad
 U\mid x=(p+q)/4,\qquad B=x/U\text{ free of primes below }P^\delta .
$$
Here $B$ is the remaining cofactor, separate from the two lists. Since $p+q\equiv4\bmod8$ and $p+q\equiv2\bmod\ell$ at odd $\ell\mid J$, we have $(x,J)=1$. Also $q\nmid x$. For each $U$ there is one reduced class modulo $JqU$ before sifting. Distinct $U$ cannot give the same $p$ after sifting, since all the selected primes are below $P^\delta$ and the cofactor has none.

For squarefree $b$ coprime to $Jq$, the constraint $b\mid B$ replaces $U$ by $Ub$, even when $(U,b)>1$. The main term is
$$
 X_U\frac{\varphi(U)}{\varphi(Ub)},\qquad
 X_U=\frac{\operatorname{Li}(2P)-\operatorname{Li}(P)}{\varphi(JqU)} .
$$
The local density is $1/\ell$ on $\ell\mid U$ and $1/(\ell-1)$ otherwise, with density zero on $Jq$. The dimension-one sieve product is $\asymp_{M,k}1/\log P$ uniformly in the choices, by Mertens' theorem. Apply the lower linear sieve at level $P^{1/3}$, with parameter $20/3>2$. Summed over $U$ and $b$, the absolute errors are $O_{A,M,k}(P/\log^A P)$ by Bombieri–Vinogradov. The moduli $JqUb$ are below $P^{0.4}$ for large $P$, and each has $O_k(1)$ representations since each prime in $U$ is at least $P^\alpha$. Summing the lower bounds gives
$$
 \gg_{M,k} \frac{P}{q^{2k+1}\log^2P}.
$$

###### The unique hit and removing unintended extra hits

Write a ratio in $R(x)$ with one signed exponent in $\{-1,0,1\}$ per prime occurrence. The part contributed by the chosen $2k$ primes equals
$$
 (-1)^s g^s,\qquad
 s=\sum_{j=0}^{k-1}(e_j+e'_j)3^j,\qquad -(d-1)\le s\le d-1 .
$$
The sign formula follows because every $3^j$ is odd. The target $-1$ is impossible, as $s=0$ is the only multiple of $d$ in this interval. The target $g$ requires even $s\equiv1\bmod d$, hence $s=1-d$. Only the choice with every exponent $-1$ works. This proves sharpness on those factors. If all cofactor exponents are zero, this gives $x/c=1/U$, or $c=xU$. If all are $1$, or all $-1$, there is no hit since $B\equiv-g^2/4$ lies outside $\pm\langle g\rangle$.

We discard inputs admitting any hit with nonconstant cofactor exponents. Write $B=m r l$ with two prime occurrences $r,l\ge P^\delta$ carrying distinct exponents $a,b\in\{-1,0,1\}$. Repeated primes are allowed. Fix the target, $U,m$, the other exponents and $a,b$. Since $B$ has prescribed invertible residue modulo $q$, eliminating $l$ fixes $r^{a-b}$ modulo $q$. This leaves at most two classes of $r$. There are $O_k(1)$ exponent choices, since $B\ll P$ is rough. For each allowed class the reciprocal sum over $P^\delta\le r\le 2P$ is $O(1/q)$ by Siegel–Walfisz and partial summation.

For given $U,m,r$, the prime $l$ is in a prescribed nonzero class modulo $q$. Write $l=l_0+qv$ and $p=4Umrl-q$. The interval for $v$ has length $Y\asymp P/(Umrq)$, at least a constant times $P^\delta/q$ for any viable triple. Count simultaneous prime values of these two linear forms in $v$ by the elementary upper-bound sieve. At all odd primes below $P^{\alpha/2}$ other than $q$ there are two distinct excluded classes, since no such prime divides $Umr$ and the two forms differ after scaling by $q$. Both prime values exceed the sieve limit. The dimension-two upper bound is $O_k(Y/\log^2 P)$, uniformly. For instance use level $P^{\delta/3}$, with at most $2^{\omega(b)}$ errors of size one for each squarefree $b$ up to that level. Their total is $O(P^{\delta/3}\log P)$, negligible compared with $Y/\log^2P$.

The reciprocal sum of rough $m\le2P$ is $O_\delta(1)$ by the Euler product over primes between $P^\delta$ and $2P$. Summing over $r,m,U$ therefore discards at most
$$
 \ll_{M,k}\frac{P}{q^{2k+2}\log^2P},
$$
a vanishing fraction. This proves all three assertions. The count for every fixed $k$ permits a diagonal sequence with $k\to\infty$. No uniform estimate as $k$ grows is asserted.

For fixed $k$, the pointwise order test with $q$ prime in this logarithmic interval does not define a finite union of residue classes on primes. Indeed each such $q$ allows at most $\varphi(d)$ classes of $p$ modulo $q$. Brun–Titchmarsh bounds the number of qualifying primes in $(P,2P]$ by
$$
 \ll_k\frac{P}{\log P}\sum_{\substack{(\log P)/2<q<3\log P\\q\ \mathrm{prime}}}\frac1q
 \ll_k\frac{P}{\log P\log\log P}.
$$
The family is infinite and has relative prime density zero. Every infinite finite union of progression classes on primes has positive relative density. One way to enlarge this family is to replace the powers of three by other odd factors. In a cyclic group of order $d$ with an odd prime factor $\ell$, $(\ell-1)/2$ independent signed choices having nonzero images in the quotient of order $\ell$ cover that quotient by Cauchy–Davenport. Use a separate list in the kernel for the remaining digits, then apply the same parity identity. The closed-walk criterion needs even less than full coverage.

The sieve inputs here are the classical linear sieve, the upper-bound sieve, Siegel–Walfisz and Bombieri–Vinogradov. The cofactor elimination adapts the [adaptive-row argument](../research/Adaptive.md#an-unconditional-obstruction-at-the-first-k-adaptive-choices). No GRH assumption enters. The rationale for retaining the actual signed phases comes from the [B4 comparison](B.md#december-31-2026--b4-bounded-character-orders-in-a-quickii-row) with family 389. The proof of this result uses elementary finite group identities and classical analytic number theory.

##### An infinite family below every two-translation occupancy threshold

[Finite calculation](../scripts/phase_sparse.py) · [Earlier occupancy test](../research/ComponentsPeriods.md)

In the ternary construction alone, the ordinary divisors of the selected primes project onto all $3^k$ classes modulo sign. This also forces existence by the earlier occupancy inequality with multipliers $-1,-p$. Here we separate the signed ratio argument from that inequality.

Fix $k\ge6$ and $M\ge1$. Keep the prime input, offset range, congruence on $p$, coprimality $(x,M)=1$ and both same-index Type II misses of the [infinite family](#infinitely-many-inputs-requiring-all-the-chosen-factors). There are
$$
 \gg_{M,k} P/(\log P)^{2k+57}
$$
such primes with $g=-p\bmod q$ of order $d=3^k 13^9$. Two lists of prime occurrences satisfy the pointwise signed ratio criterion. Every reflected hit uses at least $2k$ prime occurrences with nonzero exponent. Uniqueness is not claimed here.

Moreover, for **every** $Q\mid x$, put $W=x/Q$, $H=\langle -Q,g\rangle$, and $D=\{a\bmod q:a\mid W\}$. Then
$$
 |D\cap uH|<|H|/3\qquad\text{for every unit }u.
$$
This rules out the earlier sufficient inequality $L|D\cap uH|>\lfloor L/2\rfloor |H|$ for every odd relation of length $L$ at this offset. Length one would require $g=1$ or $Q\equiv-1$, both excluded. The claim concerns that inequality only, with the earlier notation $s=q$ and its auxiliary multiplier $q$ renamed $Q$.

###### Two sets of digits

Decompose $g=t h$ into the components of orders $m=3^k$ and $13^9$. In each list put one prime in each class $-t^{3^j}$ for $0\le j<k$. At each $0\le j<9$ append three primes to each list in classes $h^{e13^j}$, with the three values of $e$ given by
$$
 (1,5,5)\quad\text{and}\quad (1,1,5)
$$
respectively. All primes are distinct. Denote their total product by $U$. In either triple, signed choices from $\{-1,0,1\}$ cover every residue modulo 13. Successive choices starting with the lowest digit therefore give all exponents modulo $13^9$. Together with the ternary choices both ratio lists project onto $\langle\bar g\rangle$.

Write $H_0=\langle-1,g\rangle$ and require that no ratio of two distinct divisors of $B=x/U$ belong to $H_0$. Thus any hit uses only the primes of $U$. Its ternary component including the sign has the form $(-1)^s t^s$ with $|s|\le m-1$, as in the odd cycle proof. The target $-1$ is impossible. For the target $g$ one must have $s=1-m$, requiring all $2k$ ternary primes. Positivity follows from the two projected lists.

###### Counting ordinary divisor residues

In each coset of $\langle g\rangle$, at most one divisor of $B$ can contribute. The ordinary ternary choices on $U$ give the $m$ consecutive exponents $0,\ldots,m-1$ with sign $(-1)^s$. At most $(m+1)/2$ have the required sign in that coset. For the other component, the available ordinary digit sums are
$$
 S=\{a+5b:0\le a,b\le3\}.
$$
Read a prospective exponent modulo $13^9$ from its lowest digit. Starting with $C=\{0\}$, at digit $r$ keep the possible outgoing carries
$$
 C'=\{(s+c-r)/13:s\in S,\ c\in C,\ s+c\equiv r\pmod {13}\}.
$$
Only 0 and 1 can occur. Empty states are dropped. For either singleton state, eight next digits yield a singleton and four yield both carries. For the double state six yield a singleton and seven yield both. A string is accepted if its final state is nonempty, since the top carry is immaterial. Thus the number of residues is
$$
 N=(1,0)\begin{pmatrix}8&4\\6&7\end{pmatrix}^{9}\begin{pmatrix}1\\1\end{pmatrix}
   =6\,750\,828\,972.
$$
Consequently the ordinary divisors of $x$ occupy at most $N(m+1)/2<d/3$ places in every coset of $\langle g\rangle$. This also bounds divisors of $W$, and partitioning each $H$-coset into $\langle g\rangle$-cosets proves the assertion.

###### Changes to the sieve

Use the same offset sieve with this fixed $d$. Choose $g$ of order $d$ avoiding the at most 243 forbidden dual residues. Put $n=2k+54$, use $\alpha=1/(1000n)$ and keep $\delta=1/20$. The selected classes have fixed multiplicities, so $\sum_U 1/U\asymp_k q^{-n}$, $U\le P^{2n\alpha}$, and the same lower sieve gives $\gg_{M,k} P/(q^{n+1}\log^2 P)$ primes before discards. The residue of $B$ lies outside $H_0$ since $4B\equiv-g/U$ and $q\nmid4^{2d}-1$ for sufficiently large $P$.

Apply the mixed-exponent deletion in the odd cycle proof with the list of targets for the cofactor enlarged to **all** of $H_0$, a fixed $2d$ choices. Constant exponents $\pm1$ are impossible by the residue of $B$. Constant zero is the trivial ratio. For nonconstant exponents the same elimination fixes at most two classes for the first of two differently weighted primes, for each target and choice of remaining factors. The same upper bound is $O_{M,k}(P/(q^{n+2}\log^2 P))$. Thus the required restriction on $B$ holds after discarding a vanishing fraction. The argument uses the same numerator controls via $M$ and makes no claim on other offsets.

**Arbitrarily small occupancy.** Replace nine levels by a fixed $b\ge9$, so $d=3^k13^b$. The row sums of the square of the carry matrix are 148 and 163. Thus
$$
 \frac{N_b}{13^b}\le(163/169)^{\lfloor b/2\rfloor}.
$$
Indeed two steps multiply the largest possible count of continuations by at most 163, and a remaining single digit costs at most 13. For any fixed $\rho>0$, taking $b$ sufficiently large puts every occupancy fraction below $\rho$. The sieve uses $2k+6b$ selected primes and gives $\gg_{M,k,b} P/(\log P)^{2k+6b+3}$ inputs. Taking a diagonal sequence lets $k$ tend to infinity while the maximum local occupancy tends to zero. No uniformity in the two parameters is required.

##### Least nonresidue variant

Either construction can instead take $L=\log\log P$, with $L<q<2L$ and the same offset sieve. The offset band in the earlier statement changes only for this variant. Enlarge $J$ to $F=J\prod_{\ell<q,\ \ell\nmid J}\ell\le(\log P)^3$ over primes by the prime number theorem. Keep $p\equiv1\bmod J$ and prescribe a nonzero square other than $-q$ at each extra prime. At 3 use 1 since $q\equiv1\bmod3$. For an extra prime $\ell\ge5$ there are at least two nonzero squares to choose from. At odd primes of $J$ one has $p+q\equiv2$ and at 2 one has $p+q\equiv4\bmod8$. Thus $(x,F)=1$. Reciprocity, $p\equiv1\bmod8$ and the nonsquare $-g\bmod q$ make $q$ the least nonresidue. For $t=4i-1<q$ the Jacobi symbols $(p/t)$ and $(r/t)$ are 1 for $r\mid i^2$, since $t\equiv-1\bmod4v$ for odd primes $v\mid i$, and $t\equiv7\bmod8$ if $2\mid i$. Thus every earlier dual test misses. Earlier fixed-denominator hits remain possible.

With $n$ selected primes the lower sieve gives $\gg_{M,n} P/(F q^{n+1}\log^2 P)$ since the moduli still fit Bombieri–Vinogradov and omitting primes of $F$ increases the product. For mixed exponents the allowed classes of $r\bmod q$ are unchanged. The last prime $l$ now lies in one class modulo $Fq/4$ by $p=4Umrl-q$ and $(Umr,Fq)=1$. The length parameter remains $\gg P^\delta/(Fq)$. Omitting primes through $q$ in the upper sieve costs $O((\log q)^2)$ by Mertens, so the relative loss is $O_{M,n}((\log q)^2/q)=o(1)$. This leaves $\gg_{M,n}P/\log^6 P$ primes with all the row conclusions. Here $n=2k$ or $2k+6b$ with the depth $b$ fixed. For fixed order the analogous Brun–Titchmarsh upper bound on the relative prime density is $O_{M,n}(1/\log\log\log P)$.

##### Finite controls

Run `python3 -B scripts/phase.py` and `python3 -B scripts/phase_sparse.py` with SymPy. All claims in this section are finite checks.

The 71-digit prime
$$
 p=15163441284713818390653157354430332254912656139932937843940047236352121
$$
has $p\equiv1\bmod840$, $q=36451$, $g=34112$ of order $729$ and
$$
 x=1733763659\,U,\quad
 U=(2339\cdot731359)(69061\cdot433571)(465809\cdot538711)
 (7901\cdot80803)(117991\cdot482501)(27073\cdot172877).
$$
The script verifies primality by a Lucas certificate, constructs all $729$ signed choices in each list, and independently checks the counts over all $3^{13}$ divisors of $x^2$ by convolution. The only reflected hit has $c=xU$, and neither Type II test hits at $i=9113$. This example illustrates the order condition and sharpness. Its offset exceeds the logarithmic band of the asymptotic proof.

The following four-edge walks each give a Type I hit while both exact Type II tests fail at the stated index. For the three hard primes, earlier Type II hits exist elsewhere. The extra case $944329$ is the repo's [counterexample to the strict density test](../research/Saturation.md).

| Input | Offset $q$ | $A$ | $B$ | $C$ | One hit $c$ |
|---:|---:|---:|---:|---:|---:|
| 8803369 | 199 | 2 | 967 | 1138 | 15472 |
| 1001547692209 | 371 | 467 | 605831 | 885 | 9938255 |
| 100001296903369 | 327 | 2 | 2688289 | 4649858 | 4649858 |
| 1044241 | 71 | 53 | 821 | 6 | 53 |
| 6207601 | 19 | 5 | 1471 | 211 | 456570451 |
| 944329 | 183 | 2 | 376 | 314 | 12032 |

For example the first projected walk has successive vertex pairs $(2,28),(99,28),(99,1),(2,1)$ and labels $(v,t)$ equal to $(569/2,-1),(1138,-1),(569/2,-p),(1/2,-1)$. The alternating product is $-1$ modulo 199. Here $g=192$ has order 198 and $g^{99}=-1$. Thus $(-1)^u g^v=1$ implies $u+v$ is even, so the two translations in [ComponentsPeriods](../research/ComponentsPeriods.md) with multiplier parameter 1 admit no odd relation. The four-edge walk still succeeds. This observation concerns that particular choice of multipliers. On the last row three positive comparisons give the same divisor, illustrating the distinction between witness and solution counts. For each of the first three rows the [independent search](../research/reviews/Dec31Positive.md#c1-addendum--separation-from-the-two-translation-inequality) and [power table](../scripts/phase_sparse.py) both exclude the two-translation occupancy inequality for every allowed multiplier at that offset.

The script checks every divisor for each coprime offset $q\le500$ in the short range on the square $2521^2$ and on the primes in the numerator controls $(8,241),(12,1129),(12,2521),(12,12241),(16,83449),(20,2763601)$. The square gives no hit. No completion at the primes makes all denominators divisible by the numerator divided by 4. In the infinite construction any prescribed finite list of such restrictions can be avoided at once by including their divisibility factors in $M$, since the first denominator $x$ is coprime to $M$.

**Outcome (C1, X/G).** The signed count is positive on the specified overlap and the projected-order condition holds in infinitely many rows, with no bound on the number of necessary factors. The general class-number comparison remains open. An independent reviewer checked the paper argument and replay in [Dec31Positive](../research/reviews/Dec31Positive.md). The improvement over a density condition is that only an orbit, or even the displayed walk, needs to be present.

### December 31, 2026 · C3, moving Type I norm

**Gate (G).** If an inequality on the distribution of prime factors of $p^2+4q$ forces a Type I hit, only inputs failing the inequality for every eligible $q$ need further work.

**Expected outcome.** The initial search for a consequence of simultaneous Type II failure left a moving divisor condition, so that route stopped. Instead, use all prime factors of a Type I norm at a prescribed input, with no safe-prime assumption on $q$. Obtain a sufficient inequality and prove it applies to infinitely many primes in the Mordell classes with $q$ unbounded. **Kill criterion.** Stop if this gives only signs, a fixed menu, a new divisor search, or requires choosing $p$ by prescribing a solution congruence.

**Sharpened C3 test before the proof.** Seek primes where the first $K$ negative shifts all miss and the norm inequality still succeeds at the corresponding prime offsets, with $K$ arbitrary and fixed. Count only to prove the pointwise hypothesis occurs. Kill the strengthening if the norm proof depends on stipulating any successful divisor class. In the numerator suite the norm triple has gcd exactly $q$, so selecting an input with $j\nmid q$ cannot certify the stronger equation.

#### A factor inequality at a prescribed prime

[Replay](../scripts/collective.py) · [Independent review](../research/reviews/NormCriterion.md)

Take $p\equiv1\pmod4$ prime and $q$ any prime $3\bmod4$ with $(p/q)=-1$. Write $N=p^2+4q$, $n=q-1$ and
$$
 G=\{a\in(\mathbf Z/4q)^\times:(a/q)=1\}.
$$
This is cyclic of order $n$ since $n/2$ is odd. Both $-p$ and every prime factor $r$ of $N$ belong to $G$, the latter because $(r/q)=(-q/r)=1$. With $g$ a generator label each prime occurrence $r_i\equiv g^{a_i}$. Write $d(b)$ for the distance from $b$ to $n\mathbf Z$. Compute the rational number
$$
 R=\sum_{h=1}^{n-1}\prod_i\left(1-4d(ha_i)^2/n^2\right).
$$
This uses single prime labels and no products of divisors.

**Guarantee.** If $R<1$, then every class in $G$ is represented among the divisors of $N$. More precisely, if $k$ occurrences are used, each class is represented by at least $(1-R)2^k/n$ subsets of occurrences, allowing the same divisor to be counted repeatedly. Indeed Fourier inversion for independent fair binary choices gives a deviation from $1/n$ of at most
$$
 n^{-1}\sum_{h=1}^{n-1}\prod_i |\cos(\pi h a_i/n)|\le R/n .
$$
For $0\le x\le 1/2$, concavity gives $\sin(\pi x/2)\ge\sqrt2 x$, hence $\cos(\pi x)\le1-4x^2$. This proves the bound.

Take a divisor $s\equiv-p$ and its complement $w=N/s$, also $-p$ modulo $4q$. Then $a=(p+s)/(4q)$ and $v=(p+w)/(4q)$ satisfy $4qav=p(a+v)+1$. Thus $(qa,qv,pqav)$ is Type I with gcd exactly $q$, since $\gcd(a,v)=1$ and $p\nmid qav$. This uses the [existing norm identity](../research/NormDivisor.md).

#### Why the inputs need not lie in a fixed residue list

Consider the subfamily of primes $p\equiv1\bmod840$ where $q$ is the first prime $3\bmod4$ with $(p/q)=-1$, require $3\mid N$ (equivalently $q\equiv11\bmod12$ here), and require $R<1$. For any modulus $L$, choose an arbitrarily large prime $q\equiv11\bmod12$ exceeding $840L$. Restrict $p$ to $1\bmod840L$, to $1$ modulo primes $3\bmod4$ below $q$, and to any nonzero nonsquare modulo $q$. These restrictions specify the first nonresidue of this shape but specify no divisor representing the target.

For this fixed progression almost all its primes satisfy $R<1$. Indeed take primes $r\equiv g\bmod4q$ avoiding the progression modulus. Since $(r/q)=1$, exactly two unit classes modulo $r$ make $r\mid N$. For any finite set of such $r$ these events are independent in relative prime density, by the prime number theorem in progressions. Their probabilities $2/(r-1)$ have divergent sum by Dirichlet's reciprocal prime theorem. The variance of the count is at most its mean, so for every fixed $K$ the limiting proportion with fewer than $K$ factors of this class is zero, by taking arbitrarily large finite sets and applying Chebyshev. Every such factor contracts every nontrivial frequency by at least the factor $1-4/n^2$, so $K$ sufficiently large forces $R<1$. This proves infinitude with unbounded $q$.

Conversely the same progression construction with $q\equiv7\bmod12$ gives primes outside the subfamily in the same class $1\bmod L$. Thus no finite list of residue classes defines this subfamily. This is a subfamily in the Mordell classes, with no assertion of infinitude after excluding the early offsets or Type II. The inequality itself allows any prime $q$ satisfying the stated hypotheses. To enlarge the certified set, retain the signs of the paired Fourier terms at the particular target for the characters whose absolute contributions are largest and use the bound only for the remaining terms.

#### The inequality can succeed when the first K negative offsets all miss

Here is a stronger non-vacuity test for the **pointwise** guarantee above. The proof adapts the unequal-exponent sieve in [Adaptive](../research/Adaptive.md) and adds a sieve for the prime factors of all the small norms. It does not assume that any specified divisor realizes the target.

**Theorem (paper).** Fix positive integers $K,M$. For every sufficiently large $X$ there are at least $X/(\log X)^{K+3+o(1)}$ primes $X<p\le 2X$, $p\equiv1\pmod{8M}$, with the following properties.

1. The first $K$ positive integers which are quadratic nonresidues modulo $p$ are primes $q_j\equiv3\bmod8$ in $(\log\log X,2\log\log X]$. For each $j$, **neither** QuickII test at $i_j=(q_j+1)/4$ succeeds. In fact there is no solution with denominator $x_j=(p+q_j)/4$. Every dual test with $4i-1\le2\log\log X$ fails.
2. For **every** prime $q\equiv3\bmod4$ up to $(\log p)^{1/7}$ with $(p/q)=-1$, the norm test gives $R<1$. Thus each such $q$, including every $q_j$, yields a Type I solution of gcd exactly $q$. These solutions are distinct even up to permutation.

Taking $M$ a multiple of 840 puts the inputs in a Mordell class. This is a result about the first negative offsets and a growing range of norms. Other offsets, including smaller ones with positive symbol, may succeed. In particular this does not establish simultaneous failure of all Type II tests, or even all the early exclusions in the repo.

##### Setting up the progression

Put $Y=\log\log X$. Choose any $K$ distinct primes $q_j\equiv3\bmod8$ in $(Y,2Y]$ by the prime number theorem in progressions. For $i=i_j$ set $T_j=\{u/v\bmod q_j:u,v\mid i\}$. This set is inverse closed, has size at most $\tau(i)^2=Y^{o(1)}$, and excludes $-1$ since $2i<q_j$. Choose a nonsquare $a_j$ modulo $q_j$ such that
$$
 -a_j,-a_j^2\notin T_j,\qquad a_j\ne-q_h\pmod{q_j}\quad (h\ne j).
$$
At most $3|T_j|+K$ residues have been forbidden. Put
$$
 F_0=8M\prod_j i_j\prod_{\ell\le2Y,\ \ell\notin\{q_j\}}\ell,
 \qquad F=F_0\prod_j q_j ,
$$
where $\ell$ in products always denotes a prime. Require $p\equiv1\bmod F_0$ and $p\equiv a_j\bmod q_j$. This is a reduced progression since $i_j<Y$ and $M$ is fixed. The prime number theorem gives $F=(\log X)^{2+o(1)}$. Reciprocity and $p\equiv1\bmod8$ give the assertion about the first $K$ nonresidues since no multiple $2q_j$ is at most $2Y$.

On this progression $B_j=(p+q_j)/(4i_j)=1+(p-1)/(4i_j)$ is an integer, prime to $F$. It is 1 modulo each prime of $F_0$ and nonzero at the chosen $q_h$. We have $x_j=i_j B_j$ and $B_j\equiv a_j\bmod q_j$. A dual hit $q_j\mid p+4r$ with $r\mid i_j^2$ would give $-a_j\equiv r/i_j\in T_j$, which we excluded. For any other $t=4i-1\le2Y$ we have $(p/t)=1$ by the progression, as $t$ contains none of the chosen primes. A divisor $r\mid i^2$ satisfies $(r/t)=1$ by the reciprocity calculation in the [least nonresidue variant](#least-nonresidue-variant), but $p\equiv-4r\bmod t$ would give $(p/t)=-1$. This proves the entire stated dual exclusion.

##### Many rough cofactors

Write $\kappa=K+1$. Choose $\delta>0$ sufficiently small in terms of $K$ and put $z=X^\delta$. Require all $B_j$ to have no prime factor below $z$. The number of primes $p$ in the progression with this condition is
$$
 \gg_K H,\qquad H=\frac{X}{F}\left(\frac{\log(2Y)}{\log X}\right)^\kappa .
$$
Indeed sieve the primes in the progression for the $K$ forms $B_j$. At $\ell>2Y$ the roots $-q_j$ in the $p$ coordinate are distinct nonzero classes. Use the lower fundamental lemma at level $X^{1/4}$ with parameter $1/(4\delta)$ sufficiently large. The starting mass is $(\operatorname{Li}(2X)-\operatorname{Li}(X))/\varphi(F)$, the densities are $K/(\ell-1)$ outside $F$, zero on $F$, and the product follows by Mertens. The absolute error sum is $O_A(X/(\log X)^A)$ for any fixed $A$ by Bombieri–Vinogradov. To detail the weights, for squarefree $b$ prime to $F$ one pays at most $K^{\omega(b)}$ times the maximum prime progression error for $Fb<X^{1/3}$. Truncate this weight at $(\log X)^C$ and apply Bombieri–Vinogradov below the cutoff. Above it use the trivial error $O(X\log X/(Fb))$ and $\sum_{b\le X}K^{2\omega(b)}/b\ll_K(\log X)^{K^2}$, choosing $C$ large. All implied sieve constants are uniform since the omitted primes form the initial segment through $2Y$.

##### Discarding completions

A solution at $x_j$ requires a ratio of divisors of $x_j$ congruent to $-1$ or $-p$ modulo $q_j$. Indeed $(q_j y-px_j)(q_j z'-px_j)=p^2 x_j^2$ with positive factors. Split the first as $p^e c$ with $0\le e\le2$, $c\mid x_j^2$. This gives $x_j/c\equiv-p^{e-1}$, and inversion removes exponent $-1$.

Represent such a ratio by a member of $T_j$ times the product of the prime occurrences in $B_j$ with exponents in $\{-1,0,1\}$. If the exponents are constant the target would put one of $-1,-a_j,-a_j^2$ or its inverse in $T_j$. Otherwise write $B_j=m r l$ with prime occurrences $r,l\ge z$ of unequal exponents. For fixed $m$ the remaining exponent choices number $O_K(1)$ since all its prime factors exceed or equal $z$. Eliminate $l$ using $mrl\equiv a_j\bmod q_j$. The difference of the two exponents is $\pm1$ or $\pm2$, so there are $O_K(|T_j|)$ allowed classes of $r\bmod q_j$, counting both targets and all choices. This works with repeated prime occurrences as well.

For each $m,r$ imposing $mr\mid B_j$ gives one progression modulo $Fmr$. Its length parameter $X/(Fmr)$ is at least $X^{\delta/2}$ for viable pairs since $l\ge z$. Sieve the $\kappa$ forms $p,B_j/(mr),B_h$ for $h\ne j$ up to $X^{\delta/C_K}$ with $C_K$ large. Each prime in this sieve above $2Y$ sees $\kappa$ distinct roots because $mr$ is rough. The upper fundamental lemma at level $X^{\delta/4}$ gives $O_K(H/(mr))$. The elementary progression errors total $O_K(X^{\delta/4}(\log X)^\kappa)$, absorbed by this bound. The reciprocal sum over rough $m\le 3X$ is $O_K(1)$ by the Euler product. For each permitted class of $r$ between $z$ and $3X$ the reciprocal sum is $O_K(1/q_j)$ by Siegel–Walfisz and partial summation. Hence all completions together discard $O_K(H Y^{-1+o(1)})$ primes. This excludes the other QuickII test as well.

##### Sifting the norms without choosing any target divisor

Put $Q=(\log(2X))^{1/7}$. Fix any prime $q\le Q$ congruent to 3 modulo 4 and any nonzero frequency $h\bmod n$, $n=q-1$. Use the group and labels of the norm test for this $q$. For primes $\ell$ in the interval
$$
 W=\exp((\log X)^{1/100})\le\ell<z,\qquad (\ell/q)=1 ,
$$
mark $\ell$ independently with probability $w_\ell=4d(h a(\ell))^2/n^2$, where $a(\ell)$ is its label. For a fixed marking, sieve the whole integer progression for $p,B_1,\ldots,B_K$ up to $z$ and also remove the roots $p^2+4q\equiv0\bmod\ell$ at marked primes. There are exactly two such roots by reciprocity. They are additional roots since $W$ eventually exceeds every $q_j^2+4q$ and $4q$. The upper fundamental lemma at level $X^{1/4}$, dimension at most $\kappa+2$, gives
$$
 \ll_K H\prod_{\ell\ \mathrm{marked}}\left(1-\frac{2}{\ell-\kappa}\right).
$$
Here choose $\delta$ sufficiently small for this dimension too. The elementary errors $O_K(X^{1/4}(\log X)^{\kappa+2})$ are negligible even if all eligible primes are marked, by Mertens. This upper bound is uniform over markings, with the sieve product bounded in dimension by that for $\kappa+2$ roots.

For any prime counted before marking with $(p/q)=-1$, its probability of surviving equals the product of $1-w_\ell$ over the distinct eligible $\ell$ dividing its norm. This dominates its nonnegative $h$-term in $R$, which includes all factors with multiplicity. Taking expectations, the total of these $h$-terms over the sifted primes is
$$
 \ll_K H \exp\left(-2\sum_{\ell\ \mathrm{eligible}}w_\ell/\ell\right).
$$
The mean of $w$ over the group is the average of $4\min(j/r,1-j/r)^2$ for $0\le j<r$, $r=n/\gcd(h,n)\ge2$. It is $(1-r^{-2})/3$ for odd $r$ and $(1+2r^{-2})/3$ for even $r$, hence at least $8/27$. The group occupies half the reduced classes modulo $4q$. By Siegel–Walfisz and partial summation in these classes,
$$
 2\sum_{\ell\ \mathrm{eligible}}w_\ell/\ell
 \ge (8/27)(\log\log z-\log\log W)+o(1)
 = (8/27)(99/100)\log\log X+O_K(1).
$$
Uniformity follows from $4q\ll(\log W)^{15}$ and using an arbitrarily large fixed log saving before summing over classes. There are at most $Q^2$ frequency and prime pairs. Since $(8/27)(99/100)>2/7$, the sum of all eligible $R$ over all sifted primes is $o(H)$. In particular the primes failing even one inequality cost $o(H)$. Together with the previous deletion this proves the theorem.

The classical sieve inputs are the fundamental lemma, Bombieri–Vinogradov, Siegel–Walfisz and Mertens' product theorem, with the same conventions as [Adaptive](../research/Adaptive.md#sources-checked-december-12-2026-utc). No assertion about the distribution of prime factors of an individual unsifted input enters the proof.

#### Finite control and outcome

For $p=1915201$, the least nonresidue is 11. The first QuickII success is at index 12. At index 3 the dual test fails and there is no completion with denominator $478803=(p+11)/4$. Yet $R=647410434048/10^{12}<1$ for $q=11$, and the norm divisor $s=163$ gives
$$
\frac4{1915201}=\frac1{478841}+\frac1{5626237804}+\frac1{469062904342271490724}.
$$
The [replay](../scripts/collective.py) verifies the inequality, counts and exact denominators. For $q<200$ it finds no $R<1$ certificate at the three hard primes. It checks the composite and numerator controls, including $4/241$ with a certified gcd of 11, which does not give $8/241$. The separate C1 walk test succeeds at all three hard primes on rows with both QuickII tests absent.

**Outcome (C3, G).** The guarantee and its non-vacuity test succeeded. The initial attempt to infer a divisor directly from the failures was dropped. The proof gives no implication from the failures alone at an arbitrary prime. See the [independent review](../research/reviews/Dec31Positive.md), [second norm check](../research/reviews/NormCriterion.md) and [second sieve check](../research/reviews/NormSieve.md). The original forms correspondence remains open.

#### Program C retrospective

Continue C1 and C3. The walk test uses the relative positions of the signs, while the norm inequality forces full support from individual factors. The latter can be too strict even when its target occurs. The next useful strengthening would keep the few largest signed Fourier terms at the target and bound the rest. A decisive test is to get a pointwise guarantee at primes that escape both current criteria. A new claim based on simultaneous failure must specify a consequence of that failure beyond a list of missing divisors.
