# Program C · Search for a guarantee

[Program](../PROGRAM.md#c-search-for-a-guarantee) · [Assessment of the Fourier tests](#what-the-fourier-tests-settle) · Accepts only gate types G and X.

## The next proof obligation

**First priority, C3.** Work at one [residual prime](../research/Remaining.md) where both Type II tests fail at every allowed index. Derive a constraint linking indices and use it to force an exact Type I hit or exclude a defined subclass. An exact positive identity under C1 remains another possible route. See the [ranked queue](../WORKQUEUE.md) and the [benchmark comparison](#what-the-fourier-tests-settle).

**Stopping test.** A proposed implication must specify the input class it removes and the remaining exceptions. Stop if the proof assumes the hit it certifies, leaves an unrestricted divisor test, or gives only an average over inputs. The earlier logs record results and proposals in chronological order. Their next steps are superseded by this priority.

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| C1 | Exact positivity: compute the numbers of Type I and Type II solutions for every residual prime below $10^6$. Test them for exact relations with $h(-kp)$, $h(-4kp)$ for small $k$ and with representation numbers of small binary and ternary forms. After [B2](B.md#december-14-2026--b2-first-milestone), include non-square composites: coprime counts are positive at every non-square tested and vanish at every odd square by Elsholtz–Tao Prop. 1.6, so a candidate must behave the same way. Dirichlet's class number formula gives that kind of positivity for $L(1,\chi)$ with $\chi$ nonprincipal | Secondary. [Orbit test proved](#december-31-2026--c1-exact-positivity-from-sign-changes-on-an-orbit) | No exact relation among the natural candidates |
| C2 | Primality structure: after B2, list the structures available only for primes (splitting in $\mathbb Q(\zeta_{24})$, Gauss and Jacobi sums, factorization in $\mathbb Z[\zeta_{24}]$). For each, state whether it yields a fully factored integer with a divisor in the exact class required by (D) | **Killed December 14** by [B2](B.md#december-14-2026--b2-first-milestone): below $10^7$ every non-square composite has a coprime Type I or II hit | B2 shows composites behave like primes, or every candidate only gives signs |
| C3 | Use simultaneous Type II failure to force a Type I hit. A correspondence removing the [moving modulus](#december-14-2026--c3-set-up) is one possible tool. | Priority. [Norm inequality](#december-31-2026--c3-moving-type-i-norm), [odd packet](#january-1-2027-utc--c3-positivity-of-an-odd-packet) and [many gcds for almost all inputs](#january-1-2027-utc--c3-sparse-signed-certificates-at-many-gcds) | The guarantee still requires a divisor in a prescribed class or an exceptional input can satisfy all the hypotheses without the conclusion. |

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

### January 1, 2027 UTC · C3 signed norm tests

**Gate G.** At an arbitrary residual prime it would remain to force a positive signed sum after charging the omitted frequencies at some eligible norm. This is a stronger condition than simply having a divisor in the target class.

**Expected outcome and kill criterion.** Retain a vanishing proportion of signed terms in an infinite family where even all divisors cannot cover the full group. Stop if the test needs full inversion or only yields a finite list of progressions. The decoder gives gcd exactly $q$, so a numerator multiplier $j$ not dividing $q$ cannot be obtained by scaling. The full-coverage and distribution arguments below test the scope of the sufficient conditions. They do not claim to prove the pointwise step by averaging.

**Paper results.** The [target test](#single-target-norm-test) succeeds even with $q^{o(1)}$ available classes out of $q-1$. The [correlation test](#translated-correlations) gives both earlier misses with a diverging previous bound. The [first nonresidues](#first-nonresidues) extension uses Dirichlet GRH. Separate [prime distribution](#prescribed-frobenius-data), [source](#source-comparison) and [spectral](#spectral-comparison) comparisons record the limits of these inputs.

**Lean scope.** [NormSigns](../ESC/NormSigns.lean) checks positivity given the inversion identity and bounds, the correlation implication given the approximation error, the norm equation and the cleared fraction identity. The number theory, Fourier inversion and infinite families are paper proofs. No external conjecture was added to Lean.

#### Single-target norm test

This is an unconditional paper test for the [norm construction](#translated-correlations). It responds to the suggestion at the end of the C3 notebook to use a few of the largest signed terms. The missing pointwise step is now a bound on the signed head versus the unsigned tail at one eligible offset. The construction below separates this test from **all** criteria requiring the full group, even with all available factors. It is a deliberately structured family for testing the difference. It does not show that factor alignment is typical.

##### Certificate

Take $p\equiv1\bmod4$, $q\equiv3\bmod4$ primes with $(p/q)=-1$, and $N=p^2+4q$. As in the norm note work in the cyclic group $G$ of units modulo $4q$ square modulo $q$, of order $n=q-1$. Fix a generator $g$. Take any list of $k$ prime occurrences of $N$ with labels $g^{a_j}$ and let $-p=g^b$ in $G$. For $1\le h<n$ put
$$
 w_h=\prod_j |\cos(\pi h a_j/n)|,\qquad
 d_h=\cos\left(\frac{\pi h}{n}(\sum_j a_j-2b)\right)
                 \prod_j\cos(\pi h a_j/n).
$$
Fix any set $S$ of frequencies, for example those with the largest $w_h$. If
$$
 1+\sum_{h\in S} d_h>\sum_{h\notin S,\ h\ne0}w_h,\tag{1}
$$
there is a Type I solution of gcd $q$. Indeed by Fourier inversion $1+\sum_{h=1}^{n-1}d_h$ is $n/2^k$ times the count of subproducts at the target, with occurrence multiplicities. Each hit gives a genuine divisor and hence a solution. The magnitudes do not depend on $b$. In the complete list $\sum a_j-2b$ is a multiple of $n$, so the phase cosine costs only a sign. An omitted tail does not need any signs. When the signed head suffices one can stop as soon as (1) is verified. This is a sufficient inequality with no claimed runtime advantage.

##### An unconditional separation with vanishing density of retained phases

There are infinitely many primes $p\equiv1\bmod840$ with a prime $q$ as above, $q\to\infty$, for which (1) succeeds with $o(n)$ signed terms although **all divisors together** occupy at most $n^{o(1)}$ classes. The old $R$ diverges, and the dual test at $(q+1)/4$ misses. The usual first denominator may still work.

Choose $q$ large, let $m=\lfloor\sqrt{\log\log q}\rfloor$ and take $m$ selected labels of exponent 1 and $m$ of exponent 2. Choose an odd integer $b$ nearest $3m/2$, so $|3m-2b|\le2$. Vary the generator $g$ to avoid all dual hits $g^b=4r\bmod q$ for $r\mid((q+1)/4)^2$. Indeed each generator modulo $4q$ is $3\bmod4$ with projection a generator of the order-$n/2$ square group. Each forbidden residue removes at most $b$ projections. There are $\varphi(n/2)=q^{1-o(1)}$ possibilities versus $bq^{o(1)}$ exclusions. Thus $-g^b$ is $1\bmod4$ and a nonsquare modulo $q$.

For each of the $2m$ requested labels choose a distinct prime $r_j>q$ in that class modulo $4q$, of size $q^{O(1)}$. For instance add different nonzero residues modulo a prime between $2q$ and $4q$, avoid residues that would permit representatives below $q$ (at most one per label), and apply Linnik's theorem on the least prime in a reduced progression. For each such $r_j$, reciprocity gives $(-q/r_j)=(r_j/q)=1$, allowing a nonzero root of $p^2=-4q\bmod r_j$.

Impose these roots on $p$ together with $p=-g^b\bmod4q$ and $p=1\bmod840$. For $\ell=3,5,7$ impose a lift of the latter class modulo $\ell^2$ for which $\ell^2\nmid N$, possible by the simple root condition if $\ell\mid N$. At every other odd prime below $\log q$ avoid $p=0$ and the at most two norm roots. Force $p>q$ by also prescribing 1 modulo a prime between $4q$ and $8q$ different from the $r_j$. The total CRT modulus is $q^{O(m)}$ by the prime number theorem. A second application of Linnik gives a prime $p\le q^{O(m)}$. Hence
$$
 \Omega(N)\le3+O(m\log q/\log\log q)=o(\log q).
$$
Thus $\tau(N)\le2^{\Omega(N)}=n^{o(1)}$, and the midpoint bound (2) of the norm note gives $R+1\ge n^{1-o(1)}$. No choice of unused factors can fix the full-coverage deficit.

Use signed representatives $|h|\le n/2$ and take $0<|h|\le n m^{-1/3}$ for $S$. On this range the factors and phase cosine are positive for large $m$. For $|h|\le n/(10\sqrt m)$ the product of the $2m$ cosines is bounded below by an absolute positive constant by $\log\cos x\ge-Cx^2$ near zero, and so is the phase cosine. The left side of (1) is therefore $\gg n/\sqrt m$. Outside $S$ and zero, the first $m$ factors alone give $w_h\le\exp(-c m^{1/3})$ from $\cos x\le\exp(-x^2/2)$ on $[0,\pi/2]$. This proves (1) with $o(n)$ retained terms. The selected subproducts also admit a direct elementary construction in this example. The point is how little signed information suffices despite the provable sparsity of every available divisor list.

##### Exact finite test

[The replay](../scripts/norm_target.py) uses rational enclosures and integers. The relation $\sum a_j-2b\equiv0\bmod n$ is checked before using the sign shortcut. It computes only magnitudes to rank conjugate pairs, then reads their signs in that order until the lower bound becomes positive. It enumerates divisors separately to check the conclusion, the group coverage and the earlier searches. The three hard inputs are the ones in the project's HardPrimes note. These are claims at particular offsets. They do not say those primes escape all other criteria at all offsets.

**Finite controls.** The single-target test ranks conjugate pairs by magnitude and charges unexamined terms adversely. Here “completion” includes either type at $(p+q)/4$. The selected cases use a wider range of offsets than the $q<200$ test of full support. The primes already have other solutions.

| $p$ | $q$ | Signed frequencies used | Classes reached by all divisors | $s$ | Completion | Dual hit |
|---:|---:|---:|---:|---:|---|---|
| 8803369 | 311 | 34 of 309 | 55 of 310 | 9127 | yes | yes |
| 1001547692209 | 67 | 18 of 65 | 3 of 66 | 13883603 | no | no |
| 100001296903369 | 6271 | 792 of 6269 | 31 of 6270 | 3897135763 | no | no |

[Norm factors](../scripts/norm_spectrum.py) and [ternary controls](../scripts/norm_filter.py) include the composite, square and numerator suite. The ternary full-frequency test has no certificates on the three hard primes in the tested range $t<1000$.

#### Translated correlations

[Analytic sources](#source-comparison) · [Replay](../scripts/norm_spectrum.py) · [Earlier norm criterion](#december-31-2026--c3-moving-type-i-norm)

**Gate G.** At an arbitrary residual prime it remains to force a small correlation at some eligible norm, or to find a different test if this fails. The criterion is pointwise. The paper sieve below proves that it succeeds even when the earlier norm bound grows without limit and the corresponding first denominator has no solution. No claim of a priority result is intended.

##### A test retaining only some of the phases

Take $p\equiv1\bmod4$ prime, $q\equiv3\bmod4$ prime with $(p/q)=-1$, $N=p^2+4q$ and $n=q-1$. As in C3, every prime factor of $N$ belongs to the cyclic group $G$ of units modulo $4q$ square modulo $q$, of order $n$. Indeed for $r\mid N$ prime, $r\ne 2,q$ and $(r/q)=(-q/r)=1$. Also $-p\in G$.

Choose disjoint lists of distinct prime divisors of $N$, the first with product $A$ and $k$ primes, the second $b_1,\ldots,b_J$. Put
$$
 c_\chi=\prod_{r\mid A,\ r\ \mathrm{prime}}\frac{1+\chi(r)}2,\qquad
 F(y)=\sum_{\chi\in E} c_\chi\overline{\chi(y)} .
$$
Here $E$ is any set of nontrivial characters for which the omitted nontrivial characters have $\sum|c_\chi|\le\eta<1$. It suffices to retain $|c_\chi|\ge 1/(2n)$ with $\eta=1/2$. Full retention allows $\eta=0$. If
$$
 \mathcal C=\sum_{y\in G}\prod_{j=1}^J|F(y/b_j)|^2
                  <(1-\eta)^{2J}, \tag{1}
$$
then **every** class $y$ occurs as $b_j s$ for some $s\mid A$. An additional translate $b=1$ can always be included in the test if the exponent on the right also counts that translate. Indeed the full sum for $F$ equals $n2^{-k}\#\{s\mid A:s\equiv y\}-1$. A missing class would contribute at least the right side by itself. This argument also works for arbitrary multisets of prime occurrences using the corresponding subproduct multiplicities. In particular, (1) requires no selection of a candidate divisor or even a target. Expanding the product and summing over $y$ imposes $\prod_j\chi_j=\prod_j\psi_j$ on the terms $\prod_j c_{\chi_j}\overline{c_{\psi_j}}\,(\chi_j\bar\psi_j)(b_j)$, with multiplier $n$. These off-diagonal phases matter.

Taking $s'\equiv-p$ among the resulting divisors gives $w=N/s'\equiv-p\bmod4q$, $a=(p+s')/(4q)$, $v=(p+w)/(4q)$ and $4qav=p(a+v)+1$. Thus $(qa,qv,pqav)$ solves the unit fraction equation with gcd exactly $q$ since $(a,v)=1$. An input with $j\nmid q$ does not certify $4j/p$ by dividing through.

##### A range where the earlier bound necessarily fails

Let $m=n/2$, which is odd. In the earlier bound $R$, each prime occurrence with label $a_i\bmod n$ supplies $1-4\|h a_i/n\|^2$ at frequency $h$, with distance to the nearest integer. Include frequency zero and keep just $h=2j$. At each occurrence, $ja_i/m$ runs uniformly modulo one over the grid of some odd order $d$. Centered in $[-1/2,1/2]$, this is the midpoint grid. Concavity of $\log(1-4x^2)$ bounds its grid mean below by the integral, $2\log2-2$. All the values are finite. Applying the arithmetic-geometric mean inequality **after** summing these logarithms over the occurrences proves
$$
 R+1\ \ge\ \frac n2\exp(-(2-2\log2)\Omega(N)). \tag{2}
$$

Fix
$$
 2-2\log2<\theta<\log2,\qquad M\ge1,\qquad L=\log X,\quad H=\log L.
$$
Put $D_0=\operatorname{lcm}(8,M)$ and take one prime $L^\theta<q<2L^\theta$ with $q\equiv3\bmod8$ and $q\equiv1$ modulo the odd part of $D_0$. Such a prime exists for large $X$ by the prime number theorem in fixed progressions. Require $X<p\le2X$, $p$ prime, $p\equiv1\bmod D_0$ and $(p/q)=-1$.

For all but $o(X/L)$ of these primes, (1) succeeds with $\eta=1/2$, $o(n)$ retained frequencies and fixed $J=J(\theta)$, while $R\ge L^{\varepsilon(\theta)}$. Moreover **at least $\gg_{M,\theta} X/L^2$ such primes** have no completion at $x=(p+q)/4$ and no dual hit at $i=(q+1)/4$. The successful norm divisor can be taken $\le X^{o(1)}$. Earlier hits elsewhere remain possible. For $M=840$ this includes a Mordell progression. The family in the second assertion with the roughness requirement below has relative prime density zero if $q$ is fixed by the dyadic interval of $p$. It is infinite, so cannot be a finite union of progressions on primes. A natural enlargement is to replace full coverage in (1) by coverage on a prescribed coset and estimate correlations only there.

###### Lower bound and missing row

For the stronger assertion also require $x$ to have no prime below $z=X^{1/20}$. We have $(x,D_0q)=1$. For each allowed residue of $p\bmod q$ apply the lower linear sieve to primes in the resulting progression modulo $D_0q$. Outside that modulus the density for $\ell\mid x$ is $1/(\ell-1)$. At level $X^{1/3}$ the parameter is $20/3>2$. The omitted primes cost a bounded factor in the dimension-one product $\asymp_M1/L$. Bombieri–Vinogradov absorbs all progression errors even summed over $O(q)$ choices, by allowing an arbitrary fixed log saving. There are $\gg_M B$ primes with $B=X/L^2$ and the upper bound is $O_M(B)$. The upper bound per class is $O_M(B/q)$ by sieving both $p,x$ on the integer progression, omitting primes of $D_0q$.

A completion requires a divisor ratio of $x$ congruent to $-1$ or $-p$ modulo $q$. This follows by splitting $(qy-px)(qz'-px)=p^2x^2$ according to the exponent of $p$ and inverting a ratio if necessary. The dual test forbids at most $\tau(i^2)=q^{o(1)}$ classes $p\equiv-4r$, $r\mid i^2$. Constant signed exponents on the prime occurrences of $x$ give $1,x,x^{-1}$. Since $x\equiv p/4$, they cost only $O(1)$ more classes for $q>5$. All these deletions cost $o(B)$.

For unequal exponents fix the residue of $p\bmod q$ and write $x=u r l$ with $r,l\ge z$ prime occurrences carrying distinct exponents in $\{-1,0,1\}$. For fixed rough $u$ there are $O(1)$ choices for the other exponents, as $\Omega(x)=O(1)$. Eliminating $l$ by $url\equiv p/4$ leaves $r$ to a power $\pm1$ or $\pm2$, hence $O(1)$ classes of $r$. For each such $r$ the class of $l\bmod q$ is fixed. In that progression the two prime values $l,4url-q$ admit the upper bound $O(X/(urqL^2))$. Indeed its length parameter is $\gg z/q$ for a viable pair, and sieving to $X^{1/1000}$ sees two distinct roots away from $2,q$ since $ur$ is rough. The reciprocal sum over allowed $r\in[z,3X]$ is $O(1/q)$ by Siegel–Walfisz, and over rough $u\le3X$ it is $O(1)$ by Mertens. Thus this costs $O(B/q^2)$ per residue of $p$, or $O(B/q)$ total. Repeated prime occurrences cause no change.

###### Transferring a model for the norm labels

In the first assertion drop the roughness condition and put $B=X/L$. The following proof handles both cases. It adapts the exact-set argument in [MovingOffset](../research/MovingOffset.md) to the quadratic norm and to a simultaneous missing row.

Fix a small constant $\alpha>0$ and take eligible primes
$$
 I=\{r:\exp(L^\alpha)\le r\le\exp(L^{1-\alpha}),\ (r/q)=1\},
 \qquad \lambda=\sum_{r\in I}2/r=(1-2\alpha)H+o(1).
$$
There are two norm roots per such prime. All primes dividing $N$ in the indicated interval are eligible. For a prescribed set $S$ of $k\le4H$ of them, $D=\prod_{r\in S}r=X^{o(1)}$. The count with exactly this set in $I$ is
$$
 \ll B e^{-\lambda}\prod_{r\in S}(2/r). \tag{3}
$$
Indeed take the $2^k$ root classes modulo $D$. Sieve $p$, and $p+q$ in the rough case, at odd primes below $X^{1/1000}$ outside $Dq$. For $r\in I\setminus S$ remove also the two roots of $N$. These are distinct from $0,-q$ since $r>q(q+4)$ eventually. All omissions in the base sieve cost $O(1)$ as $\sum_{r\mid D}1/r=o(1)$. The dimension is bounded by four. The upper fundamental lemma or the arithmetic large sieve gives the product bound uniformly. For instance choose the large sieve limit $(X/D)^{1/2}$ and use Mertens to bound the mean log of a squarefree index in the unrestricted denominator product by $(4/1000)\log X+O(1)$. Markov's inequality retains a fixed proportion. This proves (3). At $k_0=\lfloor4H\rfloor$ or more factors, use only $k_0$ required factors, dropping extra exclusions, to get $O(B\lambda^{k_0}/k_0!)=o(B)$.

For $k<k_0$, sum (3) over ordered tuples, dividing by $k!$ and allowing repeats for an upper bound. For a failure event requiring *every* split into $A$ and $J$ reserved factors to fail, it suffices to bound failure on the split given by the first $k-J$ entries and the last $J$. The resulting bound is $O(B e^{-\lambda}\lambda^k/k!)$ times the failure probability for independent draws weighted $2/(\lambda r)$. As in MovingOffset, Siegel–Walfisz in the classes modulo $4q$ and partial summation give each label mass $(1+o(1/H))/n$ uniformly, hence comparison to independent uniform labels costs $1+o(1)$ for $k\le4H$. Here $4q\ll(\log\min I)^{O_\alpha(1)}$, so the error after summing over all classes can be made $o(1)$ by an arbitrary fixed log saving. The Poisson tails show $k/H=1-2\alpha+o(1)$ in probability on this scale.

###### The signed calculation

Choose $\rho<1$ with $\rho\log 2>\theta$, then $\alpha$ sufficiently small that $1-2\alpha>\rho$. We can assume $k-J\ge\rho H$ after discarding $o(B)$. In the uniform model,
$$
 \Delta=\frac1n\sum_{y\in G}|F(y)|^2\le\sum_{\chi\ne1}|c_\chi|^2,
 \qquad \mathbb E\sum_{\chi\ne1}|c_\chi|^2=(n-1)2^{-(k-J)}.
$$
The last equality uses $\mathbb E|(1+\chi(r))/2|^2=1/2$ for every nontrivial character. Take $0<c<\rho\log2-\theta$. With probability $1-o(1)$ over the first list, $\Delta\le L^{-c}$ by Markov. Conditional on those labels, independent reserves give $\mathbb E\mathcal C=n\Delta^J$. Choose $J>\theta/c$. A second Markov bound gives (1) with probability $1-o(1)$.

For the claimed truncation let $E=\{\chi\ne1: |c_\chi|\ge1/(2n)\}$. Choose a small $\beta>0$ with
$$
 \beta\theta+\rho\log\left(\int_0^1|\cos\pi t|^\beta dt\right)<0.
$$
This holds since the derivative at zero of the log integral is $-\log2$. For every sufficiently large character order $d$, replacing the integral by its $d$-point grid mean still leaves a fixed negative margin by convergence of Riemann sums. The probability that any *given* such character is retained is at most $(2n)^\beta$ times that mean raised to $k-J$, hence $\ll L^{-c'}$ for some $c'>0$. There are only $O(1)$ characters of smaller order. Thus $|E|=o(n)$ outside a further exceptional set of size $o(B)$ by Markov. This uses only the projected moments of the prime labels.

###### Multiplicity in the old criterion

The earlier $R$ uses $\Omega(N)$, not just the distinct factors counted in (3). With $V=X^{1/8}$, factors above $V$ contribute $O(1)$ occurrences. For odd $r\ne q$, $r^e\le V^2$, the count with $r^e\mid N$ is $O(B/r^e)$ by the same base sieve on at most two lifted root classes, omitting $r$. Neither 2 nor $q$ divides $N$. For each $r\le V$ the first power $r^e>V$ is at most $V^2$. These events together cost $O(B/\sqrt V)$ by splitting at $\sqrt V$ and using $r^e\ge r^2$ above the split. All extra copies of primes through $V$ at powers $\le V$ cost $O(B)$ in summed multiplicity since $\sum_r\sum_{e\ge2}r^{-e}<\infty$. Distinct primes outside the size interval for $I$ up to $V$ cost $O(B(2\alpha H+1))$ by Mertens. The constants here are independent of $\alpha$.

Consequently for each fixed $\xi>0$ the upper limit of the fraction on scale $B$ with $\Omega(N)>(1+\xi)H$ is $O(\alpha/\xi)$. Let $\alpha\downarrow0$. This exceptional set is independent of the choice of splitting interval. Choosing $\xi$ with $(2-2\log2)(1+\xi)<\theta$ now proves the required power growth of $R$ by (2). For (1) keep any one fixed sufficiently small $\alpha$. Since every selected factor is $\le\exp(L^{1-\alpha})$, the certified divisors are $X^{o(1)}$.

**Scope.** The exponent $\log2$ is a natural boundary for this full-coverage proof. Above it the typical total number of possible subproducts $2^{\Omega(N)}$ is less than $n$ by the same estimate. This does not rule out a hit at a single target. The binary argument differs from the ternary one in MovingOffset, where the first moment of a collision has an additional order-two term. The new pointwise test retains signed frequencies across translates, and the comparison (2) and removal of completions at the same offset are additional steps.

#### First nonresidues

This combines the [signed norm criterion](#translated-correlations) with a restricted-prime estimate from the [rank-one case](#prescribed-frobenius-data). The gate is the same pointwise correlation inequality as in the norm note. The result below tests it under simultaneous failures. It says nothing about failure at **every** offset of one prime.

##### Claim and comparison

Assume Dirichlet GRH. Fix any positive integer $K$. There is a constant $c_K>0$ such that for every sufficiently large $X$ there are at least
$$
 X\exp(-O_K(\log X/\log\log X))
$$
primes $X<p\le 2X$, $p\equiv1\bmod840$, with the following properties.

* The first $K$ positive integers that are quadratic nonresidues modulo $p$ are primes $q_1<\cdots<q_K$ in $(c_K\log X,2c_K\log X)$, all $3\bmod8$. They may be chosen in advance as below.
* **At each one** the first denominator $x_i=(p+q_i)/4$ admits no completion at all, and the dual test at $(q_i+1)/4$ misses.
* **At each one** the old C3 bound $R_i$ tends to infinity at least as a fixed power of $\log X$, yet the signed norm test succeeds with a vanishing fraction of frequencies. It supplies at least $(\log X)^{0.02}$ distinct Type I triples with gcd exactly $q_i$.

The [earlier C3 result](#december-31-2026--c3-moving-type-i-norm) has first nonresidues on the $\log\log X$ scale and $R_i<1$ unconditionally. The separate [one-offset result](#translated-correlations) separates the two norm tests unconditionally below exponent $\log 2$. Here the gain comes from selecting **atypically many** medium norm factors. The price includes a smaller family and the external rank-one hypothesis. For any one prescribed $q\asymp\log X$, typical subproduct counts are too small for full coverage.

##### 1. Choose the small congruences

Put $L=\log X$, $H=\log L$. Take a fixed $\beta>0$ sufficiently small in terms of $K$ for the fundamental lemma of sieve theory in dimension $3K+1$, with level $X^{1/4}$ and sieving limit $z=X^\beta$. Take $0<c_K<\beta/20$, $Y=2c_K L$. Let $F$ be the product of primes through $Y$, increased at primes $\le 20K+7$ to include their squares and to include 8. Then $F=X^{2c_K+o(1)}$.

Choose $K$ primes $q_i$ in $(Y/2,Y)$ as above, also congruent to 1 modulo the squares of all odd primes through $20K+7$. This uses the prime number theorem in a fixed progression. Put $N_i=p^2+4q_i$. We will use reduced classes $p\equiv B\bmod F$. At the fixed small prime powers take $B=1$, giving odd $x_i$ and, at the fixed odd primes, $x_i\equiv 1/2$ and $N_i\equiv5$ modulo their squares. Thus only a single factor 5 enters each norm there. At each remaining prime $\ell\le Y$ use any nonzero square, except take a nonsquare at the $q_i$. Exclude zeros of all $x_j,N_j$ there. This deletes at most $3K$ classes.

At $q_i$ also delete all dual hits $B\equiv-4r$ for $r\mid((q_i+1)/4)^2$, costing $q_i^{o(1)}$ classes. Delete classes where any of $1,x_i,x_i^{-1}$ equals $-1$ or $-B$ modulo $q_i$, using $x_i\equiv B/4$. These are finitely many linear or quadratic equations, none identical for large $q_i$. Thus there are at least $F\exp(-O_K(L/H))$ admissible $B$ by the prime number theorem. Reciprocity, multiplicativity and $2q_1>Y$ give exactly the asserted first $K$ nonresidues.

##### 2. Select exact medium factor sets

Fix a small constant $\alpha>0$ to be chosen last. For each $i$ let $I_i$ be the primes
$$
 \exp(L^\alpha)\le r\le\exp(L^{1-\alpha}),\qquad (r/q_i)=1.
$$
Each supplies two roots of $N_i=0\bmod r$. Roots for different rows are disjoint since $r>4Y$. They also avoid zeros of $p$ and of all $x_j$ since $r>Y^2+4Y$. Write $\lambda_i=\sum_{r\in I_i}2/(r-1)=(1-2\alpha)H+o(1)$, by Siegel–Walfisz and partial summation as in the norm note.

Take $k=\lceil 1.50 H\rceil$. Choose pairwise disjoint sets $S_i\subset I_i$ of size $k$ and one root at each chosen prime. Let $D$ be the product of the chosen primes, $D=X^{o(1)}$. For each fixed $B$ and root choice count primes in the resulting class modulo $FD$ such that

1. each $x_i$ has no prime divisor below $z$,
2. the set of medium prime divisors of $N_i$ is exactly $S_i$ for every $i$.

For each choice the count is bounded **above and below** by positive constants depending only on $K$ times
$$
 U_D=\frac{X}{\varphi(F)L\varphi(D)}
       \left(\frac{\log Y}{L}\right)^K
        \exp\left(-\sum_i\lambda_i\right).\tag{1}
$$
Here and below $\beta,c_K$ are fixed in terms of $K$. The constants can be taken independent of sufficiently small fixed $\alpha$, with the required starting $X$ allowed to depend on it.

Indeed at primes $Y<\ell<z$ outside $D$ delete $K+2\#\{i:\ell\in I_i\}$ disjoint reduced classes. The local density divides this number by $\ell-1$. These primes include every medium prime eventually. At primes in $D$ the root already enforces the required exclusions. The sieve product is as in (1) by Mertens and the negligible sum of reciprocals over $D$. The upper bound $3K/(\ell-1)$ gives uniform dimension $3K$ with the usual interval product bound from Mertens. For every squarefree sieve modulus $d\le X^{1/4}$ the Dirichlet GRH error on the interval in each reduced progression modulo $FDd$ is $O(\sqrt X L^2)$ by the classical explicit formula. This is the only use of the external hypothesis. Summing with at most $(3K)^{\omega(d)}$ choices gives $X^{3/4+o(1)}$ per fixed progression modulo $FD$, negligible against (1). The fundamental lemma with sufficiently large $1/(4\beta)$ gives the two bounds. Equivalently one may use a fixed smooth minorant and majorant and the abelian case of (2) of the filter note.

##### 3. The old test fails and the new test succeeds

Sum over the exact configurations. The factor $1/\varphi(D)$, with the root choices included, gives the weight of independent lists drawn with replacement, row $i$ using probabilities $2/((r-1)\lambda_i)$. The normalization per row is $\lambda_i^k/k!$. The probability of any repetition across or within lists is $o(1)$ by the maximum atom and $O_K(H^2)$ pairs. Hence for fixed $B$ the total count is comparable to
$$
 \frac{X}{\varphi(F)L}\left(\frac{\log Y}{L}\right)^K
 \prod_{i=1}^K e^{-\lambda_i}\frac{\lambda_i^k}{k!}.
$$
Each Poisson factor is $\exp(-O(H))$ by Stirling. These counts sum disjointly since the sets and roots were exact.

For each row the labels modulo $4q_i$ are uniform in the group of the norm note up to relative $o(1/H)$ by Siegel–Walfisz. Use $J$ fixed reserves and the signed calculation there with $k-J$ core primes. Since $1.50\log 2>1.039$, the mean squared Fourier mass is $O(L^{-0.039})$. With probability $1-o(1)$ the mass is $\le L^{-0.01}$, the retained count is $o(q_i)$ and the correlation is below $16^{-J}$ by taking $J>110$. Here the retention cutoff is $1/(4(q_i-1))$ to allow omitted mass $1/4$, which leaves the fractional-moment proof unchanged. At every target one translate then has full centered value of magnitude less than $1/2$. This gives more than $2^{k-J}/(2(q_i-1))$ distinct divisors from selected occurrences, all $X^{o(1)}$. Taking the target $-p$ gives the asserted triples. Their complementary divisors are larger than $X$, so no two selected divisors are paired with one another. In particular these completions change the first denominator. The exceptional weight is $o(1)$ relative even after the constants of (1) and the union over $K$ rows.

We also need an **upper** bound on all other prime occurrences, including powers. The following estimates are relative to (1) for a fixed progression. Above $V=X^{\beta/4}$ there are $O_\beta(1)$ factors of $N_i$. For $r>Y$ outside $D$ and $r^e\le V^2$, an added condition $r^e\mid N_i$ costs $O_K(1/r^e)$ of (1), by the upper sieve with the at most two lifted roots, omitting $r$ and enlarging the starting modulus by $r^e$. The same error estimate still suffices. For $r\in S_i$ the analogous cost is $O_K(1/r^{e-1})$ since one root was already fixed. Primes of the other sets cannot occur. The total contribution of excess copies through $V$ in expectation is bounded using $\sum_{r>Y}r^{-2}$ and $\sum_{r\mid D}1/r$. For $r\le V$ the first power exceeding $V$ lies below or at $V^2$. The probability of any such event is $o(1)$ by splitting the sum at $\sqrt V$ for unselected primes. For selected primes use $\sum_{r\mid D}1/r=o(1)$. Outside those events the expected number of unselected distinct factors through $V$ is at most $O_K(2\alpha H+1)$ by Mertens outside the medium interval. Small primes through $Y$ contribute precisely the one 5.

By Markov, taking $\alpha$ sufficiently small in terms of $K$, a fixed positive proportion remains with $\Omega(N_i)\le1.56H$ simultaneously. The norm note's midpoint inequality gives
$$
 R_i+1\ge (q_i-1)\exp(-(2-2\log2)\,1.56H)/2\gg_K L^{0.04}.
$$

##### 4. Why the corresponding first denominators still fail

Work **inside each fixed progression modulo $FD$**, so the cost of the rare medium-factor events is retained. A completion at $x_i$ requires a ratio of prime occurrences with exponents in $\{-1,0,1\}$ equal to $-1$ or $-p$ modulo $q_i$. Constant exponents were excluded in step 1. For unequal exponents write $x_i=u r l$ where $r,l\ge z$ are prime occurrences with different exponents. The number of exponent patterns for given rough $u$ is bounded in terms of $\beta$. Using $url\equiv B/4\bmod q_i$ to eliminate $l$ leaves $r$ to a power $\pm1$ or $\pm2$, so only $O_K(1)$ possible classes. The reciprocal sum over eligible $r\in[z,3X]$ is $O_K(1/q_i)$ by Siegel–Walfisz. The reciprocal sum over rough $u\le3X$ is $O_K(1)$ by Mertens.

For fixed $u,r$, $p=4url-q_i$ forces $l$ into one class modulo $FD/4$, since $u,r$ are units there. This progression has length parameter $\asymp X/(urFD)\gg z/(FD)$ whenever a pair is viable. Sieve $l,p$ and the other $K-1$ numerators $p+q_j$ at primes above $Y$ outside $D$ up to $X^{\beta/C}$ for a sufficiently large constant $C=C(K)$. All $K+1$ linear roots are distinct there since $ur$ is rough and the shifts are distinct and small. Also exclude the two norm roots for each eligible row at all remaining medium primes outside $D$, all below this cutoff eventually and distinct from the linear roots. The integer upper sieve in dimension $3K+1$ therefore gives
$$
 \ll_K \frac{X}{urFD}\left(\frac{\log Y}{L}\right)^{K+1}
 \exp\left(-\sum_j\lambda_j\right).
$$
For example take level $X^{\beta/3}$ and use the elementary progression error of one per residue. This fits because $FD<X^{\beta/5}$ eventually. Since $F/\varphi(F)\asymp\log Y$ and $D/\varphi(D)\sim1$, summing costs only $O_K(U_D/q_i)$. This handles repeated occurrences too. Summing the $K$ losses preserves a positive proportion. Finally sum over the admissible $B$ and use step 3 to get the claimed lower bound.

The result concerns the first negative symbols, not the first shifts of either sign. Nothing in the proof excludes an earlier success of the direct Type II search at a positive symbol. All asymptotic constants are allowed to depend on fixed $K$.

#### Prescribed Frobenius data

**Scope.** This is a cross-project paper deduction. The pointwise test is unconditional. The distribution theorem uses Artin holomorphy and RH. The proposed gate for Program C is a sufficient inequality on a selected set of phases, independent of the two target classes. At an arbitrary residual prime one would still have to force that inequality at some offset, or replace it where the prime factors are too sparse. The distribution estimate does not discharge this obligation.

The [existing moving-offset proof](../research/MovingOffset.md) counts collisions at one prime offset with a splitting restriction on $p+14$. Here we prescribe data on $p$ itself, even of density $X^{-0.49+o(1)}$, and count **multiple** completions of both types at a growing list of possibly composite offsets. We do not impose the splitting restriction on $p+14$. The two results apply to different sets.

##### A test at one prime

Let $p\equiv1\pmod4$ be prime, $3\le t<p$ with $t\equiv3\pmod4$, $x=(p+t)/4$ and $U=(\mathbb Z/t)^\times$ of order $N$. We have $\gcd(x,pt)=1$. For $c\mid x^2$, put $e=x^2/c$. The following rows give $(y,z)$ with $4/p=1/x+1/y+1/z$.

| $x/c$ in $U$ | $y$ | $z$ |
|---|---|---|
| $-1$ | $p(x+c)/t$ | $p(x+e)/t$ |
| $-p$ | $p(x+pc)/t$ | $(px+e)/t$ |

Indeed the target gives both divisibilities, and $(ty-px)(tz-px)=p^2x^2$. In the first row both entries are multiples of $p$ (Type II), in the second only $y$ is (Type I). Distinct $c$ give distinct ordered pairs and at worst a factor two is lost on forgetting order.

Take $n$ distinct core primes $r\mid x$ and $J\ge1$ other distinct primes $b_j\mid x$. Let $\mu$ be the distribution in $U$ of $\prod r^{u_r}$ for independent uniform $u_r\in\{-1,0,1\}$. Put
$$
 f(a)=N\mu(a)-1=\sum_{\chi\ne1}A_\chi\overline{\chi(a)},\qquad
 A_\chi=\prod_r ((1+\chi(r)+\overline{\chi(r)})/3) .
$$
Keep just $|A_\chi|\ge 1/(4N)$ in this sum, obtaining $f_*$ with $\|f-f_*\|_\infty\le 1/4$. Here is a sufficient inequality.
$$
 W=\sum_{a\in U}\prod_{j=1}^J|f_*(a/b_j)|^2 < 16^{-J}.\tag{1}
$$
At each $a$ some translate has absolute value below $1/4$, so $\mu(a/b_j)>1/(2N)$. This supplies $>3^n/(2N)$ different rational products $b_j\prod r^{u_r}$ representing $a$. Unique factorization distinguishes them, and each is $x/c$ for an integral $c\mid x^2$. Thus (1) gives $>3^n/(4N)$ unordered completions of **each** type. One can evaluate $W/N$ as the trivial coefficient of the product by character convolution. This is a sufficient test using the phases, with no optimization claim. The exact integer version with full $f$ uses threshold $4^{-J}$.

##### Uniform theorem conditional on Artin holomorphy and RH

Use natural logs, $L=\log X$, $H=\log L$. Fix $\theta,\sigma,\eta>0$, $0<\varepsilon<1$, $b\ge0$ and $A>0$ with
$$
 \theta+\sigma<(1-b)\log3.
$$
Before selecting $p$, specify $1\le T\le L^b$ distinct offsets $3\le t_i\le L^\theta$, all $3\bmod4$. Also specify a finite Galois extension $E/\mathbb Q$ containing $i=\sqrt{-1}$ and a nonempty union $C$ of conjugacy classes in its group $G$ fixing $i$. In the orthonormal basis of irreducible characters write
$$
 1_C=\sum c_\chi\chi,\qquad \delta=|C|/|G|,\qquad B=\sum |c_\chi|\chi(1).
$$
Allow everything specified to vary with $X$, subject to
$$
 \log(|G|\operatorname{rad}|\mathrm{disc}(E)|)\le L^A,\qquad B/\delta\le X^{1/2-\eta}.
$$
Assume for every nontrivial irreducible Artin representation used below, including Dirichlet twists, that its completed function is entire and all its zeros are on the critical line. Include RH for zeta.

Among unramified primes $X<p\le2X$ with $\mathrm{Frob}_p\in C$, numbering $\sim\delta X/L$, all except a **relative** $O(\exp(-cTH))$ have at least $(1-\varepsilon)T$ offsets where (1) gives at least $L^\sigma$ unordered completions of each type at that very $x_i=(p+t_i)/4$. Here $c>0$ depends only on the fixed parameters. For an offset tending to infinity the retained spectrum may simultaneously be required to be $o(N)$, with the quantitative interpretation below. No choice of offsets after seeing $p$ is assumed.

###### 1. A uniform prime estimate and its source

[OpenAI VII, grand RH](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L191-L202) treats every rank and unitary cuspidal representation. [VIII, strong Artin and local factors](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.tex#L5414-L5465) identifies the Artin function using the dual with the stated Frobenius convention. A finite-image irreducible has unitary central character under this correspondence. A finite-order norm twist in the pole exception must be trivial. These statements together would give the hypothesis in every rank. The [GLN assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L111-L144) likewise lists data existence, standard RH and strong Artin clauses. A [fixed-character prime sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/HeckeRiemannHypothesis.lean#L28-L34) with an unspecified character-dependent constant would not justify the growing family. We use the analytic hypothesis above directly. We have not certified either external proof.

Let $D\le X$ be squarefree, coprime to the field discriminant, and $(u,D)=1$. For fixed smooth $w$ compactly supported in $(0,\infty)$ the weighted sum over unramified filtered primes $p\equiv u\pmod D$ is
$$
 \sum (\log p) w(p/X)
 =\frac{\delta X}{\varphi(D)}\int_0^\infty w(v)\,dv
 +O_w(B\sqrt X\, L^{O_A(1)}).\tag{2}
$$
Indeed, $E\cap\mathbb Q(\zeta_D)$ is unramified at every finite prime, hence trivial by Minkowski. Use character orthogonality modulo $D$. In the direct product the twists $\chi\otimes\psi$ are irreducible, with a trivial representation only for the trivial pair. The progression coefficients have absolute sum one.

Here are details of uniformity. In the compositum, at a ramified prime $\ell$ of index $e$, a degree $d$ Artin conductor exponent is at most $2d/e$ times the local different exponent, by the ramification group formula and $h\le2(h-1)$ for nontrivial group orders $h$. The latter exponent is at most $e-1+e v_\ell(e)$ by differentiating an Eisenstein polynomial over the unramified part (nonzero derivative terms have distinct valuations modulo $e$). Since $e\mid |G|\varphi(D)$, the conductor $F$ satisfies
$$
 \log F\le 2d(\log\operatorname{rad}|\mathrm{disc}(E)|+\log |G|+2\log D).
$$
For a single twist the smooth explicit formula costs $O_w(\sqrt X(\log F+d))$ including prime powers with their local coefficients. In detail, Mellin inversion of the logarithmic derivative gives the possible pole term at 1, zero terms $-X^\rho\widehat w(\rho)$, and an archimedean and pole-at-zero contribution $O_w(\log F+d)$. One can shift to $\Re s=-1/2$ using the functional equation there and the absolutely convergent dual series at $3/2$. Gamma parameters are 0 or 1. In the order-one completed product (clear zeta's poles), the real logarithmic derivative at 2 gives
$\sum_{\rho=1/2+i\gamma}(1+\gamma^2)^{-1}\ll\log F+d$.
Indeed the real constant cancels by the functional equation on the critical line, and the Euler logarithmic derivative at 2 is $O(d)$. The order bound also follows by Brauer induction from order-one Hecke functions and entireness after clearing poles. Rapid Mellin decay now gives the asserted cost uniformly in degree. Removing higher prime powers and ramified primes costs $O_w(d(\sqrt X L^2+\log\operatorname{rad}|\mathrm{disc}(E)|+\log D))$. Summing gives (2). Fixed majorants and minorants approaching the interval indicator give the count asymptotic by (2) at $D=1$.

###### 2. From prime sums to many independent lists

Choose $a>0$ small and $\rho$ with
$$
 (\theta+\sigma)/\log3<\rho<1-b-2a .
$$
Use only primes $r$ unramified in $E$ in
$I=[\exp(L^a),\exp(L^{1-b-a})]$.
Their mass $\lambda=\sum 1/(r-1)=(1-b-2a)H+o(1)$ follows by Mertens, since only $O(L^A)$ primes are removed. At a given $r$, the events $r\mid x_i$ are disjoint reduced classes $p\equiv-t_i\pmod r$. Model the different $r$ independently, assigning row $i$ with probability $1/(r-1)$ each, or assigning no row with the remaining probability.

For clarity, the following comparison is for positive upper bounds on bad events. Use a nonnegative fixed bump majorizing the interval and normalize weights by $\delta X\int w$. A prescribed set of assignments on distinct primes has model probability $1/\varphi(D)$ for their product $D$, and (2) gives additive error $X^{-\eta+o(1)}$. For exact configurations of size $\le K=\lceil10TH\rceil$, exclude all other assignments by Bonferroni to an even order $R$ just above $100TH$. All products used have
$\log D=O(TH L^{1-b-a})=o(L)$.
Even the total number of terms over all short configurations is at most $(1+T|I\cap\mathbb Z|)^{O(TH)}=X^{o(1)}$. The sum of model truncation errors is bounded by
$e^{T\lambda}(T\lambda)^{R+1}/(R+1)!$,
using the next elementary symmetric sum and then summing over specified assignments. The tail above $K$ costs at most $(T\lambda)^K/K!$ by a factorial moment, plus the same total arithmetic error. Both model errors are $\exp(-\Omega(TH))$. Thus an arbitrary union of short configurations is bounded by its model mass plus these errors, which are still exponentially small in $TH$ since $b<1$.

Any particular short configuration has model mass at most
$$
 (1+o(1))e^{-T\lambda}\prod_{r\ \mathrm{assigned}}1/(r-1),
$$
as omitted factors cost $O(TK/\min I)$ in the exponent. Apart from the prefactor this is exactly the probability of those distinct entries in $T$ independent Poisson lists of mean $\lambda$, each drawing prime $r$ with weight $1/((r-1)\lambda)$. Drop the restriction against repeated entries for upper bounds, treating draws as abstract labeled slots. For row $i$, the law of a single residue modulo $t_i$ is uniform on $U_i$ up to a relative $o(1/(TH))$ by Siegel–Walfisz and partial summation. In fact $t_i\le(\log\min I)^{\theta/a}$ and the integrated error can be made $O(L^{-M})$ for any fixed $M$, including the negligible ramification deletion. Hence replacing all labels by uniform labels costs a factor $1+o(1)$ on short lists. Now drop the total size cutoff. Failure means no suitable split of the slots exists, so a successful split in the model on distinct primes gives a genuine arithmetic certificate.

###### 3. Multiplicity, translation and retained spectrum

In each independent list take $n=\lceil\rho H\rceil$ core entries followed by a fixed $J$ further entries. A shortage has probability $L^{-\Omega(1)}$ by the Poisson lower tail. For uniform labels,
$$
 \Delta=N\sum_a\mu(a)^2-1=\sum_{\chi\ne1}|A_\chi|^2,\qquad
 \mathbb E\Delta\le N3^{-n}+2^{\omega(t)}(5/9)^n .
$$
Indeed the single-step squared multiplier averages to $1/3$ unless the nontrivial character is quadratic, when it is $5/9$. The odd prime power unit groups are cyclic, so the number of quadratic characters is at most $2^{\omega(t)}=L^{o(1)}$. Thus for a fixed $d>0$, $\Delta\le L^{-d}$ except with probability $O(L^{-d})$. Given the core, Parseval and independent translates yield $\mathbb E(W\mid\mathrm{core})\le N\Delta^J$. Choose $Jd>\theta+d$. Markov proves (1) outside probability $O(L^{-d})$ on good cores, and $3^n/(4N)>L^\sigma$ eventually.

Even few frequencies suffice in this argument. For $Z(z)=|1+z+z^{-1}|/3$ on the unit circle, $\int\log Z=-\log3$ in Haar probability by $(z^3-1)/(z(z-1))$ and integrability at the roots. For some fixed small $s>0$,
$\log\int Z^s<-s\theta/\rho$,
by the right derivative at zero. By Riemann sums this strict inequality holds with a uniform margin over uniform roots of unity of all orders $m>m_0$ for some fixed $m_0$. Markov applied to $|A_\chi|^s$ bounds the probability of retention for each such character by $L^{-2h}$ for a fixed $h>0$. A further Markov bound shows that except with probability $O(L^{-h})$ the retained count is at most
$$
 N L^{-h}+\sum_{m\le m_0}m^{\omega(t)} .
$$
The second term is $t^{o(1)}$ as $t\to\infty$.

Each independent row therefore fails with probability $O(L^{-c_0})$ for fixed $c_0>0$. Failure of at least $\varepsilon T$ rows costs at most $2^T(O(L^{-c_0}))^{\varepsilon T}$. Applying step 2 and using $\log p\asymp L$ on the interval proves the theorem.

##### Two tests of the scope

**The large least nonresidue regime.** Take $Y=\kappa L H$, $0<\kappa<1/(2\log 2)$. Require $p\equiv1\bmod840$ and prescribe $(p/\ell)$ arbitrarily for every prime $7<\ell\le Y$. Use the cyclotomic field at 840 and the independent quadratic characters of conductors $\ell$. These conditions select one element of an abelian group, $B=1$ and $\delta=1/(\varphi(840)2^{\pi(Y)-4})=X^{-\kappa\log2+o(1)}$. The logarithmic ramification bound holds with $A=2$ for large $X$. Only Dirichlet GRH is needed here.

Choose every sign positive. Reciprocity and multiplicativity show the least quadratic nonresidue exceeds $Y$. For every $Y$-smooth $t=4i-1$ the dual test $r\mid i^2$, $t\mid p+4r$ fails. Indeed $(r/t)=1$ by reciprocity at odd factors of $i$ and $t\equiv7\bmod8$ if $i$ is even, whereas $(-p/t)=-1$. Also the [inverse Type I test](../research/Remaining.md) requires $(d/p)=-1$, excluding all $Y$-smooth $d$. Yet almost every prime in this family has both types of actual solutions at almost all the prescribed offsets even if all are near $Y$. For example take $\theta=1.02$, $b=0.03$, $\sigma=0.03$ and $T=\lfloor L^b\rfloor$. The direct denominator and the dual test use different divisor sets. These primes need not delay the direct Type II search. The result is uniform per prescription and does not rule out exceptions within it.

**Where growing rank enters.** One can simultaneously require an independently chosen polynomial of degree $m\sim\alpha L$ to stay irreducible modulo $p$ if $(\alpha+\kappa)\log2<1/2$. More precisely one can construct such a polynomial before selecting $p$. In $S_m$ the indicator of a single $m$-cycle is $\det(1-g\mid\mathrm{Std})/m$, by the multiplicity of eigenvalue 1 on the permutation space and $(z^m-1)/(z-1)$ at 1. Expanding in exterior powers gives $B\le2^{m-1}/m$, density $1/m$. The ratio multiplies with the abelian one. This is well within (2) even though $m!$ exceeds every fixed power of $X$.

For existence take a monic polynomial with squarefree reductions at three distinct primes of size $O(m)$ greater than $m$, of factorization types $(m)$, $(m-1,1)$ and $(2,1,\ldots,1)$. Finite fields have irreducibles of every degree. Frobenius then gives transitivity, a point stabilizer transitive on the rest, and a transposition, hence the full symmetric group. At a further prime $r>\max(Y,8m,840)$ of size $O(Y+m)$ distinct from the others impose the polynomial $(z^2-r)\prod_{j=1}^{m-2}(z-j)$ modulo $r^2$. Its discriminant has valuation exactly one there. CRT gives coefficients of size polynomial in $L$, so the logarithm of the absolute discriminant of the polynomial is $O(m\log L)$ by the resultant determinant. Only primes dividing it can ramify in the splitting field. Its unique quadratic subfield ramifies at $r$ and the abelian field above does not, proving disjointness by the abelianization of $S_m$. The bad primes dividing the polynomial discriminant can simply be omitted at negligible cost.

The nonabelian test illustrates what the high-rank input buys. It does not identify the set of primes where all early direct searches fail as a Frobenius condition. That is an important remaining distinction.

#### Source comparison

I checked the following statements and their supporting constructions in [family 389 at a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026). I treat the new manuscript claims as hypotheses. The [formalization scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md#L1-L41) includes the generalized Ramanujan comparator for cuspidal $\mathrm{GL}_n$. It does not claim verification of the general polynomial-fibre or quartic-window statements. I did not build the external Lean tree or audit the manuscripts end to end.

There are three different conclusions. A [signed correlation test](#translated-correlations) certifies new norm hits unconditionally. A [spectral estimate](#spectral-comparison) gives a conditional quantitative improvement for varying integer inputs, with primality left open. The quartic encoding works exactly, including the zeros of a count, but does not force its positivity.

##### XIX actually can select a single fibre

The [polynomial-fibre proposition, lines 24620–24708](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L24620-L24708) is more useful than the introductory example. Take $\mathbf G_m^4$ over $\mathbb Q$, one standard character per coordinate and trivial arithmetic data. The product character grades every weight positively and the monoid is $\mathbb A^4$. Take
$$
 P(s,t,a,q)=(st-4q,s-4qa),\qquad y=(p^2,-p).
$$
Use the standard basic tests $|u|_\ell^{1/2}1_{\mathbb Z_\ell}(u)$ in each coordinate at finite places and a smooth function supported in a compact subset of the positive real orthant times $\prod|u|^{1/2}$ at infinity. Compact support in the open group removes the initial boundary terms. The rational factors cancel by the product formula. The [local theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L11784-L11835) includes compact group tests and external products. The [global theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L11933-L12002) permits the finite congruence cuts. For a finite range of eligible prime $q$ select the fourth coordinate by disjoint smooth bumps on the real line, and take cutoffs equal to one at all possible positive integral $s,t,a$. Then the original period on this fibre is precisely
$$
 \sum_q\ \sum_{\substack{s\mid p^2+4q\\s\equiv-p\bmod4q}}1.
$$
The dual is the single period of $\mathcal F(\beta(P-y)f)$, with a smooth origin bump $\beta$ vanishing at every other lattice point. The [summation theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L21930-L21959) retains the dual boundary. Its seminorm bounds are on a fixed stage. Neither uniform cancellation as $p,q$ and the cutoffs vary nor a positive lower bound is among its conclusions.

For the two-coordinate fibre $st=A$ and $m=4q$, weight $s$ by a character $\chi$ on the subgroup $G$ of units square modulo $q$, extended by zero on the other residues. This is a locally constant multiplier at $2,q$. One obtains exactly the coefficient
$$
 \sum_{s\mid A}\chi(s)
  =\frac1m\sum_{u,v\in\mathbb Z}
       \left(\sum_{a\in G}\chi(a)e^{2\pi i u a/m}\right)
         \widehat W_A(u/m,v),
$$
where $W_A(s,t)$ is a smooth compact positive-orthant cutoff equal to one at the desired pairs times $\beta(st-A)$, with $\beta(0)=1$ and support in $(-1/2,1/2)$. The real Fourier transform has the negative-exponent convention. Ordinary Poisson on the progressions $(a+m\mathbb Z)\times\mathbb Z$ proves this specialization independently. In contrast the [double standard character on one coordinate](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L585-L641) first combines the two valuations, giving the ordinary divisor function. That erases the label on the first factor. Keeping the separate factors gives our signed $c_\chi$ exactly after division by $2^{\omega(A)}$ for squarefree $A$. The gain comes from **correlating the coefficients across translates** before taking absolute values.

For $2-2\log 2<\theta<\log2$ and the specified $q\asymp(\log X)^\theta$, the [proof](#translated-correlations) supplies $\gg X/\log^2 X$ primes with no completion at $(p+q)/4$, no dual hit at $(q+1)/4$, and an earlier C3 error bound $R$ growing as a power of $\log X$. The signed test with only $o(q)$ frequencies nevertheless covers every target in the norm group. This adapts the repo's MovingOffset argument to the two roots of the norm, with a new deterministic correlation test. The polynomial-fibre theorem identifies the coefficients. The finite identity and classical sieve suffice for the result.

##### XX can put the exact answer and a miss on the same quartic

The [signed lattice sum definition, lines 425–443](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex#L425-L443) admits the indicator of the two displayed polynomial equalities with $p,q$ supplied, and $1\le s,t,a\le X^4$ for $1\le p,q\le X$, $X$ large. All relevant variables fit. This gives integer weights, denominator exponent zero and error identically zero. The [reserve-window lemma and proof, lines 7221–7263](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex#L7221-L7263) therefore give an exact semialgebraic window for that count on the same quartic carrying the [cuspidal poles](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex#L206-L235). Exactness for sufficiently large heights also follows by integrality with error $o(1)$. The parameters can be chosen **after** the graph. At a common sufficiently large height one setting has count zero, another strictly positive, with identical total count and pole data. The replay gives examples. A bound for a specified window needs information beyond the unweighted graph. Using the stronger [Poisson sampling theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex#L7319-L7351) would require uniform arithmetic descriptions and tail bounds for both arrays including dual boundary terms. The simple window construction needs neither.

##### XXI, VII and the determinant orbit

[XXI, lines 291–313](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXI/paper.tex#L291-L313) concerns discrete representations or the specified normalized inductions, with one generic place or infinitely many tempered places. The [Kuznetsov period, lines 102406–102453](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXI/paper.tex#L102406-L102453) gives polynomial control of a distribution on tests. Neither licenses applying a prime eigenvalue bound directly to an indicator of divisors. For congruence surfaces the precise usable conclusion is [VII, lines 3182–3238](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L3182-L3238). The residual characters restrict to constants on the chosen component. The continuous spectrum is tempered and the cuspidal contribution uses the new assertion.

The [determinant calculation](#spectral-comparison) applies the gap to a single projective congruence class in the orbit of $\operatorname{diag}(q,4)$. It gives balanced norm hits for integers $P\equiv1\bmod840$ with no small factors for each $q\le X^{1/3-\epsilon}$, against $X^{10/37-\epsilon}$ by the same argument at spectral parameter $7/64$. The conclusion has no fixed-input implication. This isolates a quantitative use beyond GRH while respecting the repo's exclusion of a standalone average from program C.

##### Exact controls

[Python replay](../scripts/norm_spectrum.py) uses rational arithmetic and SymPy. At $p=46235281$, $q=31$, the chosen denominator has no completion and the dual test misses. The norm uses $A=5\cdot19\cdot41\cdot173\cdot43321$ and translates $1,67,1093$. Omit the two characters of order 3, each of magnitude $1/32$ in the normalized sum. The correlation is $12994425/536870912<(15/16)^6$, whereas $R=1105714591742/1037970703125>1$. The smaller successful divisor is $19\cdot41\cdot173$. This finite example illustrates the pointwise test and lies outside the $3\bmod8$ restriction used only in the sieve.

For the three hard primes, no eligible prime $q<200$ gives all-class coverage even using *all* divisors, so (1) cannot work there. At $p=1001547692209$ actual hits occur at $67,131$, illustrating the cost of all-class coverage. The script checks the composite, square and numerator controls and verifies exact denominators for each hit. No success in these controls certifies a forbidden stronger numerator. These checks are finite and separate from the analytic arguments.

#### Spectral comparison

[Source audit](#source-comparison) · [Repo determinant calculation](../research/InverseSum.md#determinant-representation-and-uniform-congruence-count)

**Paper deduction conditional on the spectral gap.** Assume the spectral conclusion of [VII, lines 3184–3191](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L3184-L3191) on congruence quotients. For any $0<\epsilon<1/3$ there is $\delta>0$ such that, for every sufficiently large $X$ and every prime
$$
 11\le q\le X^{1/3-\epsilon},\qquad q\equiv3\bmod4,
$$
there are at least $X^{1-o(1)}/q^{3/2}$ distinct **integers** $P$ between $X/2$ and $101X$ with all the following properties.

* $P\equiv1\bmod840$ and every prime factor of $P$ exceeds $X^\delta$.
* $(P/q)=-1$ and $P^2+4q=sw'$ with $s,w'\asymp X$, $s\equiv w'\equiv-P\bmod 4q$.
* The exact three-term identity at $P$ obtained from $s,w'$ has denominator gcd $q$.

This is a count of balanced hits across varying inputs, **not a prime theorem**. It is type A by the repository gate. It makes explicit the gain of the new spectral claim while exposing its limits. The count uses one specific determinant orbit. It makes no assertion that the exponent is optimal.

##### One level condition

Write
$$
 A=\operatorname{diag}(q,4),\quad g=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z),
 \qquad g^\top A g=\begin{pmatrix}s&x\\x&w\end{pmatrix}.
$$
Use $P=x+100s$, so adding 100 times the first column to the second gives the determinant identity with $w'=w+200x+10^4s$. Impose
$$
 g\equiv\begin{pmatrix}1&q^{-1}-100\\0&1\end{pmatrix}\bmod840,\qquad 101c+d=0\bmod q .
$$
Then $P\equiv1\bmod840$ and $s+P\equiv0\bmod4$. Modulo $q$, $s+P\equiv4c(101c+d)$ with $c$ a unit since the second row cannot vanish. Thus $s\equiv-P\bmod4q$, $(P/q)=-1$, and the same congruence follows for $w'$. The mod-$q$ condition fixes exactly one projective lower row. These two conditions are a single coset for left multiplication by $\Gamma=\Gamma_0(q)\cap\Gamma(840)$, of index $\asymp q$, by reduction and CRT. This saves estimating individual residue classes modulo $q$.

Use the region $s+w\le X$, removing $s<X/100$ by bounding it from above by $10s+w/10\le X/5$. On what remains $|x|\le X/2$, giving the stated bounds on $P,s,w'$. For $a'=(P+s)/(4q)$, $v'=(P+w')/(4q)$ the determinant implies $4qa'v'=P(a'+v')+1$. Thus $(qa',qv',Pqa'v')$ works, with gcd $q$ since $(a',v')=1$.

##### Ball count with a growing level

Let $U=(4q)^{-1/4}A^{1/2}$, $Y=X/\sqrt{4q}$. Both regions are of the form $\|UgV\|_F^2\le Y'$ with $(V,Y')=(1,Y)$ or $(\operatorname{diag}(\sqrt{10},1/\sqrt{10}),Y/5)$. Equivalently
$$
 d(z,gVi)\le R,\quad z=U^{-1}i=i\sqrt q/2,\quad 2\cosh R=Y'.
$$
The hyperbolic area of the ball is $W=\pi(Y'-2)$. For a squarefree integer $h$ prime to $840q$ impose also $h\mid P$. At each $\ell\mid h$, the fraction of allowed matrices in $\mathrm{SL}_2(\mathbb F_\ell)$ is
$$
 \nu_\ell=\frac{\ell-1}{\ell(\ell+(-4q/\ell))}.
$$
Indeed the first column is uniform nonzero. Its norm vanishes on two punctured lines in the split case and nowhere otherwise. If $s=0$ the determinant excludes $x=0$. Otherwise the column shear makes $P$ uniform. The accepted coset is therefore a union of $K=\nu(h)|\mathrm{SL}_2(\mathbb Z/h)|\ll h^2$ cosets for left multiplication by $\Gamma_h=\Gamma\cap\Gamma(h)$, with $\nu$ extended multiplicatively. The bound follows from the product of the local counts $(\ell\mp1)(\ell-1)$, each $\le\ell^2$.

Put $\varrho=(\log X)^{-4}$. The count in either region is
$$
 \frac{W}{\operatorname{area}(\Gamma\backslash\mathbb H)}\nu(h)
 +O\left(\varrho\,\frac Wq\nu(h)
       +\varrho^{-2} q^{1/4}h\sqrt W\log X\right). \tag{3}
$$
Here are details to check uniformity.

* On $\Gamma_h\backslash\mathbb H$, radial convolution by the unnormalized ball has norm $O(\sqrt W\log(2W))$ off constants. By the spectral theorem and the spherical mean formula the multiplier at eigenvalue $1/4+t^2$ is $2\pi\int_0^R\varphi_t(u)\sinh u\,du$. The spherical mean formula follows by averaging the Laplace equation in polar coordinates. For real $t$ its normalized solution is the angular mean of $(\cosh u-\sinh u\cos\phi)^{-1/2-it}$, by averaging the plane wave $y^{1/2+it}$. Its modulus is bounded by $O((1+u)e^{-u/2})$ using $e^{-u}+e^u\phi^2$ near zero for $u\ge1$. The same radial formula holds on the continuous spectrum by spectral calculus. The assumed gap is used precisely in taking $t$ real.
* Project a mass-one bump of radius $\varrho$ centered at $z$ and bounded by $O(\varrho^{-2})$ onto the quotient by summing lifts. Its $L^2$ norm in hyperbolic area measure is $\ll q^{1/4}/\varrho$. Indeed the overlap multiplicity is bounded by the number of integral matrices moving $z$ by at most $2\varrho$, which is $O(\sqrt q)$. For $z=iy$ the squared norm after conjugation is $a^2+d^2+b^2/y^2+c^2y^2$, giving this bound for $y=\sqrt q/2$. At the other end sum one such bump at $\gamma Vi$ for each of the $K$ cosets. The total $L^2$ norm is $\ll\sqrt K/\varrho$. All lifts are indexed by distinct integral matrices and overlap is bounded by the corresponding count at the fixed $Vi$.
* Pair the projected bumps against the ball and unfold. The constant part is $KW/\operatorname{area}(\Gamma_h\backslash\mathbb H)$, giving the displayed main term since $\Gamma_h$ has index $|\mathrm{SL}_2(\mathbb Z/h)|$ in $\Gamma$. Neither group contains $-1$, so the hyperbolic areas have this ratio. The matrix coefficient off constants gives the second error. Radii $R\pm 2\varrho$ sandwich the count and change area by a relative $O(\varrho)$.

##### Rough values and the gain

For $h\le X^\kappa$ with $\kappa=\epsilon/4$, sum the absolute errors in (3). As $\sum_{h\le D}\nu(h)\ll\log(2D)$ on squarefree integers by the Euler product, the first error totals $o(W/(q\log X))$. For the second, the ratio to $W/q$ is
$$
 \ll (\log X)^9 X^{2\kappa}q^{3/2}/\sqrt X\ll (\log X)^9 X^{-\epsilon}.
$$
The local densities are $1/\ell+O(1/\ell^2)$ uniformly away from $840q$, giving a dimension-one product $\asymp1/\log X$ up to $X^\delta$ for fixed $\delta$. No prime dividing $840q$ can divide $P$. Apply the lower and upper fundamental lemma at level $X^\kappa$ with fixed $\delta$ small enough for relative sieve errors below $1/4$. Use the lower bound on the original ball and subtract the upper bound on the covering ball for the removed region. Their main terms have ratio tending to five with the same local densities, so this leaves $\gg_\epsilon W/(q\log X)$ matrices. For each $P$, each divisor $s$ fixes all entries of the sheared form. The integral determinant-one automorphisms of $\operatorname{diag}(q,4)$ are just $\pm1$ by its unique shortest direction. The multiplicity is thus at most $2\tau(P^2+4q)=X^{o(1)}$.

With an exceptional spectral parameter bounded by $\sigma$, the same mean estimate costs $W^\sigma$ more. The available exponent is then any
$$
 \gamma<\frac{1/2-\sigma}{5/4+(1/2-\sigma)/2}.
$$
For the $7/64$ comparison in [VII, lines 387–390](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L387-L390), this gives $10/37$ instead of $1/3$. These are exponents for this proof. At fixed prescribed $P$ even the main term per unit interval suggested by the total is only of order $q^{-3/2}$. The sieve cannot isolate primes, and the spectral error does not approach the precision of a single coefficient.

**Outcome, January 1 UTC (C3, G).** The signed target guarantee passed its separation test. Independent agent reviews covered [the target and controls](../research/reviews/NormTarget.md), [both distribution arguments](../research/reviews/NormAnalytic.md) and [the first nonresidues](../research/reviews/NormFirst.md). The source comparisons do not certify the external manuscripts. Next seek a guarantee that uses the dependence between unexamined terms instead of bounding every omitted contribution separately.

### January 1, 2027 UTC · C3 positivity of an odd packet

**Gate G.** At an arbitrary residual prime one would still have to force a positive lower bound on the target after grouping related Fourier terms, or find another mechanism where this fails.

**Expected outcome and kill criterion.** Seek a sufficient pointwise test with a provable saving over the individual absolute-tail bound on an infinite, nonperiodic family. Require savings even compared with optimal selection of individual signs at the same input and eligible offset. Stop if this only changes the enumeration order or requires full Fourier inversion. The norm decoder has gcd $q$, so the condition cannot certify the stronger numerator $4j$ by division unless $j\mid q$.

**Pointwise paper result.** One aggregate sign can suffice with only fixed-precision bounds on the magnitudes, even if the [single-target inequality](#single-target-norm-test) must retain a power of $q$ individual terms at that same input and offset. A packet here means a sum over a specified set of frequencies. We use the odd frequencies together and need no signed contribution from the even ones.

#### A determinant forces the next sign

Take the same $p,q,G,n,g,b$ as in the single-target norm test. Group the occurrences of primes dividing $N=p^2+4q$ into $k$ blocks with labels $a_i$. Use all occurrences, grouping any leftover cofactor as a single block if desired. A product of blocks is a divisor. The labels sum to $2b\bmod n$. Write $C_j$ for the number of subproducts of blocks with label $b+j$, including the possible empty product and counting occurrences. Complementation gives $C_j=C_{-j}$. Thus, with $M=2^k$,
$$
 D_h=M^{-1}\sum_j C_j e^{2\pi ihj/n}
 =\cos\left(\pi h(\sum_i a_i-2b)/n\right)\prod_i\cos(\pi h a_i/n)
$$
is real, $D_{-h}=D_h$, and $w_h=|D_h|$ is the product of the individual cosine magnitudes. The following certificate only uses bounds on the **aggregate** $w_h$ and some sampled signs of $D_h$.

For frequencies $i,j$ the Gram matrix of the characters at $0,i,i+j$ under the probability weights $C_j/M$ is positive semidefinite. Consequently
$$
 D_i^2+D_j^2+D_{i+j}^2-2D_iD_jD_{i+j}\le1.
$$
If
$$
 w_i^2+w_j^2+w_{i+j}^2+2w_iw_jw_{i+j}>1,\tag{P}
$$
then all three signs exist and their product is positive. The check can use lower bounds throughout. Record any signs, close under (P) and conjugation, and let $A$ be any set of odd frequencies known to be positive. Then
$$
 2\sum_{h\in A} w_h>\sum_{h\ {\rm odd}} w_h\tag{Q}
$$
suffices for a Type I triple of gcd exactly $q$. In fact
$$
 \sum_{h\ {\rm odd}} D_h=\frac{n}{2M}(C_0-C_{n/2}).
$$
This follows by subtracting the sum on the even subgroup from the complete sum. In (Q) one can compare the lower mass of $A$ with the upper mass of its odd complement. No sign of an even term is charged to the count, although such signs can help propagate (P). The strict comparison discards some actual hits, for example a list containing a block with label $n/2$ cancels all odd frequencies.

**What is saved.** The comparison below is with a certificate that charges each omitted term of the original Fourier sum independently by its magnitude. It remains valid for an optimal choice of the retained terms. It is not an information lower bound for arbitrary algorithms. For instance, given every individual cosine magnitude at frequency one and one aggregate sign, Chebyshev polynomials recover the signs on the complete list when none of those magnitudes is zero. A zero makes odd terms vanish. Exact algebraic conjugation can also relate coefficients with a common character order. The determinant uses only inequalities in the aggregate magnitudes and remains valid with coarse bounds. We do not count the evaluations of those magnitude bounds as sign samples or claim an improvement in runtime.

#### The number of sign samples for arbitrary blocks

Here is a bound even without alignment of the labels. Put $\eta=1/(4M)$. In the system of sign equations (P), the signs at $w_h\ge\eta$ can be fixed with at most
$$
 2^{k+1}+\left\lceil 10\sqrt k/\eta\right\rceil^k
$$
sign samples. In particular, for $k=o(\sqrt{\log n})$ this bound is $n^{o(1)}$. Whenever $C_0>C_{n/2}$, the omitted odd mass below $\eta$ is at most $n/(8M)$, so these samples suffice for (Q). The deterministic criterion itself requires no prior knowledge of the counts.

To prove the bound put $\delta=\eta/(10\sqrt k)$ and consider the full-rank lattice in $\mathbb Z^{k+1}$ of vectors $(h,z_1,\ldots,z_k)$ with $z_i\equiv h a_i\bmod n$. In the box $|h|\le n/2$, $|z_i|\le\delta n$,
$$
 w_h^2\ge1-k\pi^2\delta^2>1-\eta^2.
$$
In each represented class modulo twice the lattice take a vector of least Euclidean norm inside the box. It costs at most one sign. For any other vector $u$ of that class and representative $v$ with $u\ne\pm v$, the two vectors $(u\pm v)/2$ are in the lattice and in the box. Both have strictly smaller norm than $u$ by the parallelogram law. Apply (P) to their sum and induct on norm. Opposite vectors have identical signs. This determines all signs in the box, including when the map from frequencies to label residues has a kernel.

Partition the centered unit cube of the $k$ fractional coordinates $ha_i/n\bmod1$ into cells of side at most $\delta$. Any two frequencies in one cell differ by a frequency in the box, choosing the centered representative of the difference of their first coordinates. Among $w_h\ge\eta$ in each cell, one sign now gives all the others by (P). This proves the bound. Even the label geometry can be omitted in selecting samples. Write all available (P) relations and conjugation as linear equations over $\mathbf F_2$ on the sign bits of nonzero magnitudes. The argument proves an upper bound on the dimension of the projection of the solution space to the requested coordinates. A basis of coordinate functionals on that projection selects at most that many samples using the aggregate magnitudes alone. This argument for the sample bound assumes exact comparisons. The following family only needs fixed precision.

#### One sign with both earlier searches missing

Fix $\theta>\log 2$ and any sufficiently small $\xi>0$ with $(1+\xi)\log2<\theta$. Use natural logs, $L=\log X$, $H=\log L$. At each large dyadic $X$, take any prime $L^\theta<q<2L^\theta$ with $q\equiv3\bmod8$, $q\equiv1\bmod525$. Such a choice exists by the prime number theorem in a fixed progression. There are primes $X<p\le2X$, $p\equiv1\bmod840$, with all the following properties at this same $q$.

* Neither a completion at $(p+q)/4$ nor the dual test at $(q+1)/4$ works.
* A certificate by (P) and (Q) uses just the sign of $D_1$ and fixed-precision bounds on the aggregate magnitudes. It gives a Type I solution with gcd exactly $q$.
* The old individual-tail criterion requires at least $q^{1-(1+\xi)\log 2/\theta-o(1)}$ retained terms, even allowing any sublist or grouping of prime occurrences of $N$. Even all divisors cannot give full coverage.

The arithmetic construction prescribes a bounded number of factors and is a separation example. The packet theorem and sign-sample bound apply independently of these prescriptions.

**Coarse certificate.** It suffices to have the following inequalities, which use constants independent of $p,q$.
$$
 D_1>0,\quad w_1^2>1-10^{-13},\quad
 w_h\ge10^{-6}\quad(1\le h\le n/6),\quad
 w_h\ge 1/2\quad(1\le h\le n/40),\quad
 w_h\le1/200\quad(n/6<h\le n/2).
$$
Apply (P) with $i=1$ successively through $\lfloor n/6\rfloor$, then use conjugation. The odd positive mass from $0<|h|\le n/40$ alone is at least $n/80-O(1)$, while the remaining uncertified odd frequencies have mass at most $n/200$. Hence (Q).

Take $b=23$ and require $-p=g^b$. Select 15 distinct prime factors with label 1 and 15 with label 2. Use the remaining cofactor as a block. Its label must be $2b-45=1\bmod n$. Consequently $D_h=\cos^{16}(\pi h/n)\cos^{15}(2\pi h/n)$. This verifies the bounds. Through $n/6$ use $(3/4)^8 2^{-15}>10^{-6}$, and through $n/40$ use $0.98^{31}>1/2$. Between $n/6$ and $n/4$ the second factor costs at most $2^{-15}$, and above $n/4$ the first costs at most $2^{-8}$. The selected labels also give direct subproducts in this example. The comparison is between sufficient inequalities.

**Realization at primes.** Vary $g$ to avoid the dual hits and the constant-exponent completions at $x=(p+q)/4$. As in the [earlier construction](#an-unconditional-separation-with-vanishing-density-of-retained-phases), there are $q^{1-o(1)}$ generator projections modulo $q$ and each forbidden residue of $p$ eliminates at most 23. Dual hits cost $q^{o(1)}$ residues. The equations equating $1,x,x^{-1}$ with $-1$ or $-p$ cost $O(1)$ since $x\equiv p/4$. In each prescribed factor class choose distinct primes $r_j>q^3$ of size $q^{O(1)}$ by Linnik. To enforce the lower bound impose separate nonzero residues modulo an auxiliary prime between $q^4$ and $2q^4$, each chosen larger than $q^3$. Each $r_j$ gives two roots of $N$ by reciprocity. Choose one root per prime. These roots avoid $p=0,-q$ since $r_j>q(q+4)$.

Require $p\equiv1\bmod4200$ and impose these roots and the chosen residue at $q$. The resulting reduced class modulo $F=4200q\prod_j r_j=L^{O_\theta(1)}$ has $\gcd(x,F)=1$ and exactly one factor 5 and no 2,3,7 or $q$ in $N$. In this class impose that $x$ have no prime factor below $z=X^{1/20}$. The same lower linear sieve as in [the one-offset argument](#lower-bound-and-missing-row), at level $X^{1/3}$ with Bombieri–Vinogradov and the fixed extra logarithmic cost of $F$, supplies $\gg B$, where $B=X/(\varphi(F)L^2)$. The sieve product outside $F$ is comparable to $1/L$ since only boundedly many primes are omitted and $x$ has one root of probability $1/(r-1)$ at each remaining prime $r$. The integer upper sieve on $p,x$ gives $O(B)$.

Deleting completions at $x$ costs $O(B/q)$. Indeed the unequal-exponent argument in that same section writes $x=u r l$ with $r,l\ge z$ prime occurrences of distinct exponents. The rough part $u$ has only boundedly many exponent patterns. Eliminating $l$ restricts $r$ to boundedly many classes modulo $q$, with reciprocal sum $O(1/q)$ by Siegel–Walfisz. The last prime $l$ is in a single progression modulo $F/4$ for fixed $u,r$, since $ur$ is a unit. Its length parameter is $\gg z/F$ if viable. The two linear primes $l,4url-q$ cost $O(X/(urFL^2))$ by sieving to $X^{1/1000}$ since $ur$ is rough. The reciprocal sum of rough $u$ is bounded by Mertens.

**Controlling unused factors.** We give details to ensure that the comparison holds even with the whole norm. For $V=X^{1/10}$, imposing a power $r^e\le V^2$ in $N$ for $r\nmid F$ costs $O(B/r^e)$ by the two lifted roots and the same upper sieve. For selected primes the cost is $O(B/r^{e-1})$. Other primes of $F$ have fixed multiplicities. By the first-power-above-$V$ argument in [the multiplicity calculation](#multiplicity-in-the-old-criterion), exceptional larger powers of primes through $V$ cost $o(B)$ and the extra copies through $V$ cost $O(B)$ in total multiplicity. Primes above $V$ contribute $O(1)$.

For distinct unselected factors outside $[H^2,X^{1/(10H)}]$ up to $V$, the sum of these upper bounds is $O(B\log H)$ by Mertens. Inside this range put $\nu(r)=2$ if $(r/q)=1$ and 0 otherwise. For any fixed $0<\alpha<\xi/16$,
$$
 \lambda=\sum_{r\nmid F}\nu(r)/r\le (1+\alpha)H+O(1)
$$
where the sum is over the indicated range. Indeed use $2/r$ through $\exp(L^\alpha)$ and Siegel–Walfisz above that cutoff since $q\le(\log\exp(L^\alpha))^{O_\theta(1/\alpha)}$. Take $j=\lfloor\xi H/8\rfloor$, assuming $\xi<1$. A product $D$ of $j$ such primes is at most $X^{1/80}$ and $\sum_{r\mid D}1/r=o(1)$. Hence the upper sieve on $p,x$ in the root classes modulo $FD$ costs $O(B\prod_{r\mid D}\nu(r)/r)$ with uniform constant. Thus the number of inputs having at least $t=\lceil(1+\xi/2)H\rceil$ distinct unselected factors in this range is
$$
 \ll B\frac{\lambda^j}{j!\binom tj}\le B\,O\big((\lambda/(t-j))^j\big)=o(B).
$$
Markov for the other factors proves $\Omega(N)\le(1+\xi)H$ outside $o(B)$ more inputs.

For any list of $k'\le\Omega(N)$ disjoint blocks, the probability distribution $\mu$ of the subproducts has at most $2^{k'}$ atoms. Parseval gives $\sum_h w_h\ge\sum_h w_h^2=n\sum_a\mu(a)^2\ge n/2^{k'}$. With the individual-tail rule, $1+|S|>\sum_h w_h-1-|S|$ is necessary. This proves the claimed lower bound, even if $S$ is chosen optimally. Finally $\tau(N)\le2^{\Omega(N)}=o(n)$. The primes in the construction, making one choice of the data per dyadic interval and retaining the roughness restriction, form an infinite set of relative prime density zero by the $O(B)$ estimate. No finite union of residue classes on primes has these properties.

#### What exact aggregate magnitudes already determine

This comparison concerns complete block lists, with the center fixed as in the odd-packet test. It explains why a claim about a number of sampled signs must specify the certificate and the precision allowed.

**Proposition.** For $n=2m$ with $m$ odd, all the **exact aggregate** magnitudes $w_h$ of a complete list determine its centered probability function up to translation by $m$. If $w_1\ne0$, one sign, that of $D_1$, resolves the ambiguity. If $w_1=0$, every odd coefficient vanishes and no sign is required. The list length need not be known. This is a uniqueness assertion. It supplies neither an efficient inversion algorithm nor a guarantee of a hit from a few coarse magnitude bounds.

Use the rational Laurent polynomial
$$
 P(z)=2^{-k}z^{-b}\prod_{i=1}^k(1+z^{a_i}).
$$
The evaluations on the $n$th roots are real by symmetry and equal to $D_h$. Suppose $P,Q$ are two such polynomials with identical magnitudes. At each order $d\mid n$, either both vanish at all primitive roots, or the two values agree up to a sign $\sigma_d$ common to all primitive roots, by cyclotomic conjugacy.

We claim that if $d\mid n$, $D=d\ell\mid n$ for an odd prime $\ell$, and order $d$ is nonvanishing, then $D$ is nonvanishing and $\sigma_D=\sigma_d$. Nonvanishing follows by raising a possible equation $z^{a_i}=-1$ to the odd power $\ell$. The sign argument must also cover $\ell\mid d$, where reduction in the residue field alone can give zero on both sides.

Write $d=t\ell^e$, $\ell\nmid t$. Work in a common local field containing a primitive $t$th root $\xi$ and compatible primitive $\ell^s$th roots $\zeta_s$ for $s=e,e+1$, with $\zeta_0=1$. Evaluate at $z_s=\xi\zeta_s$. The prime-to-$\ell$ roots retain their orders in the residue field, and each $\zeta_s$ reduces to one. Thus the monomial, power of two, and factors with $\xi^{a_i}\ne-1$ have the same nonzero reductions for both $s$.

For $\xi^{a_i}=-1$, nonvanishing at order $d$ forces $e>0$ and $v_i=\operatorname{ord}_\ell(a_i)<e$. Take nonnegative representatives of all labels. Put $\rho_s=1-\zeta_s$ for positive $s$. Then
$$
 \frac{1-\zeta_s^{a_i}}{\rho_s^{\ell^{v_i}}}
 \quad\text{reduces to}\quad a_i/\ell^{v_i}\pmod\ell
$$
in the residue field. Indeed $\operatorname{ord}_{\rho_s}(\ell)=\varphi(\ell^s)>\ell^{v_i}$ in the normalization $\operatorname{ord}_{\rho_s}(\rho_s)=1$, by the cyclotomic Eisenstein polynomial. The expansion of $1-(1-\rho_s)^{\ell^{v_i}}$ has leading residue coefficient one after division by $\rho_s^{\ell^{v_i}}$, since all intermediate binomial coefficients are multiples of $\ell$ and the exponent is odd. Raising the base to the remaining prime-to-$\ell$ power supplies the indicated unit.

Consequently the valuation of $P(z_s)$ in that normalization is $\sum_{\xi^{a_i}=-1}\ell^{v_i}$, the same integer for both $s$, and its normalized unit has the same nonzero reduction for both. At $s=0$ all factors are already units. The same statement holds for $Q$, with identical total valuation by equality up to sign. Thus the two ratios $P(z_s)/Q(z_s)$ reduce to the same unit. The signs coincide because $\ell$ is odd.

All odd **orders** (even frequencies) are linked to order one where the value is 1, since a root of odd order cannot have a power equal to $-1$. Every nonvanishing even order (odd frequency) connects upwards to $n$ by odd prime steps. The odd frequencies therefore have just one common sign ambiguity. Multiplication by $(-1)^h$ is precisely translation by $m$, proving the proposition.

**The ambiguity can matter.** In the formal block model $n=6$, use labels $(1,2,5)$ with $b=1$, or $(5,2,5)$ with $b=3$. Both satisfy the centering condition and have odd target labels. Replacing 1 by $-1$ translates the uncentered distribution by $-1$ and the change of center translates it by $-2$ more. The two centered distributions have the same magnitudes. Direct expansion gives different counts at the center. This example is about formal labels and makes no claim that these exact two lists arise from arithmetic norms.

#### Exact controls for the packet

[Replay](../scripts/norm_packets.py) · [Independent review](../research/reviews/NormPackets.md) · [Comparison with direct search and Type II](#what-the-fourier-tests-settle)

The script tests full lists of prime occurrences, using only rational bounds from [the target replay](../scripts/norm_target.py). It samples signs in decreasing order of the upper magnitude on odd frequencies and propagates (P). A frequency and its conjugate count as one sample on **both** sides. The last cost column is a rigorous lower bound for the original individual-tail inequality on this list, obtained by putting the largest possible upper weights first and even granting them positive signs. It need not be attained.

| $p$ | $q$ | Samples used | Old samples necessary | A divisor $s$ |
|---:|---:|---:|---:|---:|
| 8803369 | 311 | 10 | $\ge14$ | 9127 |
| 1001547692209 | 67 | 2 | $\ge9$ | 13883603 |
| 100001296903369 | 3191 | 13 | $\ge136$ | 171 |
| 100001296903369 | 6271 | 4 | $\ge368$ | 3897135763 |

At $q=67$ and $q=6271$ both the completion at $(p+q)/4$ and the dual test at $(q+1)/4$ miss, as checked in the [target replay](../scripts/norm_target.py). At $q=311$ both succeed, and at $q=3191$ the first succeeds. The independent count of subset products gives $C_0=2,C_{n/2}=0$ on each row. In the scan through $q<200$ with a cap of 16 samples, only the middle hard input passes, at $q=67$. The script also checks the composite, square and numerator suite, including the gcd of the actual decoded triples. These are finite controls.

**Outcome (C3, G).** A single sampled sign with fixed-precision aggregate bounds separates the packet from independent tail charges, even with both earlier misses at the same offset. This leaves a need to force the packet inequality from less restricted input data. An extension could use complements of other subgroups when $C_0=C_{n/2}$ or combine several norm rows, retaining the exact comparison against the old bound.

**Review and Lean scope.** [Independent review](../research/reviews/NormPackets.md) covers the odd-packet argument, finite controls and exact-data comparison. The new lemmas in [NormSigns](../ESC/NormSigns.lean) prove the determinant inequality from a positive semidefinite form, the sign implication, and the positive count difference from the stated odd inversion identity and bounds. Fourier inversion and the proof of arithmetic supply are on paper.

### January 1, 2027 UTC · C3 sparse signed certificates at many gcds

**Gate G.** At an arbitrary residual prime one would need a positive signed margin for at least one eligible offset after keeping at most a power-saving fraction of frequencies, or a different argument when no such factors exist.

**Expected outcome and kill criterion.** Seek a deterministic test certifying many completions at one target, with a proof that it succeeds at many different gcds on unprescribed prime inputs where both older searches fail at their respective offsets and the unsigned bound diverges. Stop if it only bounds an average number of divisors or relies on prescribing individual factors by CRT. The decoder gives gcd $q$, so when $j$ does not divide $q$ the constructed triples cannot certify $4j/p$ by scaling.

#### Pointwise test and non-vacuity theorem

**Unconditional paper result.** Use natural logs, $L=\log X$, $H=\log L$. Fix $\epsilon>0$ and any fixed reduced class $p\equiv a_0\bmod M$ with $4\mid M$ and $a_0\equiv1\bmod4$. Thus one can use any of the six Mordell classes. For all but $o(X/L)$ primes of this class in $(X,2X]$, at least
$$
 L^{4-3\log3-\epsilon}
$$
different primes $q\equiv3\bmod4$ in $(L^2,2L^2]$ have **all** the following properties.

1. $(p/q)=-1$. Neither the dual test at $(q+1)/4$ nor any completion at $x=(p+q)/4$ works.
2. For $N=p^2+4q$, the earlier C3 majorant $R$ on the **entire** norm exceeds $L^{0.06}$.
3. The single-target signed test using at most $(q-1)L^{-c}$ signed frequencies for an absolute $c>0$ certifies at least $L^{0.07}$ different Type I solutions of gcd exactly $q$. They use a selected product of $k=\lceil3H\rceil$ distinct norm primes at most $\exp(L/H^3)$ each. No prime factor is prescribed in advance.

The exponent $4-3\log3$ is about $0.704$. The small factor sets used in this statement are unusual for a single $q$. The point of the proof is to find many such $q$ on the **same** input. The result does not say that a prime which has missed all earlier offsets is typical among the primes of its progression.

**The deterministic rule.** Use $G,n=q-1,w_h,d_h$ from the single-target test, with target $-p$ and the $k$ selected distinct primes. For $S=\{1\le h<n:w_h\ge1/(4n)\}$ require
$$
 |S|\le nL^{-c},\qquad 1+\sum_{h\in S}d_h\ge1/2.\tag{A}
$$
The omitted mass is at most $1/4$. At least $2^k/(4n)$ subproducts therefore hit the target, exceeding $L^{0.07}$ eventually since $3\log2-2>0.079$. They are distinct divisors below $\exp(kL/H^3)=X^{o(1)}$. Each complement is larger than $X$, so none of these hits are paired with one another. The norm decoder gives the asserted solutions. This step is valid prime by prime. Only the proof of supply below uses a distribution over inputs. The [quantitative proof](../research/reviews/NormAbundance.md) sharpens the exceptional count to $O_{M,\epsilon}(X/L^{1+0.0001})$ and permits $c=0.0001$. The lemma `massFloor` in [NormSigns](../ESC/NormSigns.lean) checks the deterministic mass bound from the inversion formula.

#### Counting the candidate offsets

Take a small fixed $0<\alpha<1/10$ and use the interval
$$
 I=[\exp(L^\alpha),\exp(L^{1-\alpha})],\qquad \lambda=(1-2\alpha)H .
$$
For fixed $q$, let $E_q$ require $(p/q)=-1$ and **exactly** $k$ distinct primes of $I$ dividing $N$. Write $P_X$ for the number of input primes and take probabilities uniformly among them. Put $\pi_k=e^{-\lambda}\lambda^k/k!$. Then uniformly for the allowed $q\ne q'$,
$$
 \Pr(E_q)=(1+o(1))\pi_k/2,\qquad
 \Pr(E_q\cap E_{q'})=(1+o(1))\pi_k^2/4.\tag{B}
$$
Here and below all limits in $X$ are for fixed $\alpha$.

To see the degree of uniformity needed, condition first on one or two reduced residues for $p$ at $q,q'$. At a prime $r\in I$ there are $\nu_q(r)=2$ roots for $p^2=-4q$ if $(r/q)=1$ and zero otherwise, by reciprocity. The two norms have disjoint roots because $r>4|q-q'|$. If also tracking $x$, the single class $p=-q$ is disjoint from these roots as $r>q^2+4q' +4q$. All are units. Model one independent choice at each $r$ among these classes, each with probability $1/(r-1)$, or none. In any row the sum of its probabilities is $\lambda+o(1)$, even with error $O_A(L^{-A})$ for any fixed $A$, by Siegel–Walfisz and partial summation with $q\ll(\log\min I)^{2/\alpha}$.

Here are details justifying this model for rare events. For any subfamily of exact lists of total length at most $20H$, sum over the specified primes and use Bonferroni through the next even integer above $200H$ to exclude additional marked primes. Use also the adjacent odd truncation for lower bounds. All moduli are $M$ times the specified $q$ or $qq'$ times a squarefree product of $O(H)$ primes from $I$, hence $X^{o(1)}$. For each product, assigning the roles (specified row or exclusion) and the roots costs at most $C^{O(H)}=L^{O(1)}$ for an absolute $C$. We use unordered sets here. The initial reduced residues cost at most $O(L^4)$ more. Conditioning on one or two fixed residues instead of summing over them also loses at most $O(L^4)$ on normalization, absorbed by the same arbitrary saving. Therefore Bombieri–Vinogradov with an arbitrary fixed log saving bounds the total normalized discrepancy by $O_A(L^{-A})$ for every fixed $A$. Equivalently use the prime-count version with main term $\int_X^{2X}dt/\log t$ and divide by $P_X$, using the fixed-progression prime number theorem. This argument permits arbitrary restrictions on the selected lists and the initial residues. For the model, the truncation error summed over those lists is bounded by $\exp(4H)(4H)^j/j!$ for the next omitted order $j\ge200H$, by the elementary symmetric sum bound. This is $O(L^{-100})$.

In the model any prescribed disjoint lists of primes in the rows have probability
$$
 (1+o(1))\prod_{\rm rows}\left(e^{-\lambda}\prod_{r\text{ in row}}\frac{\nu(r)}{r-1}\right)
$$
uniformly up to that length, with $\nu(r)=1$ for the optional $x$ row. Indeed, the sum of squared local probabilities and the cost of skipping the specified primes in the avoidance product are $o(1)$. Summing a row of length $j$ now gives $e^{-\lambda}\lambda^j/j!$ times $1+o(1)$. This follows by ordering the draws, dividing by $j!$ and sampling with weights proportional to $\nu(r)/(r-1)$. Repetitions across or within lists have probability $o(1)$ by the maximum atom. This proves (B), since precisely half the nonzero residues at each $q$ are allowed. It also shows that, relative to $E_q$, the $x$ row has at most $1.1H$ entries outside probability $o(1)$, by summing the joint formula through $\lfloor1.1H\rfloor$ and using the Poisson tail.

Let $Z=\sum_q 1_{E_q}$. By Stirling,
$$
 \pi_k=L^{-I_\alpha+o(1)},\qquad
 I_\alpha=3\log(3/(1-2\alpha))-3+1-2\alpha.
$$
Consequently $\mu=\mathbf E Z=L^{2-I_\alpha+o(1)}$ by the prime number theorem modulo 4. For sufficiently small $\alpha$, $\mu\to\infty$, and (B) gives $\mathrm{Var}(Z)=o(\mu^2)$. In particular $Z\ge\mu/2$ outside probability $o(1)$.

#### Certifying one target without translating the list

In the list law for $E_q$, the labels of the selected primes are independent uniform elements of $G$ up to a relative factor $1+o(1)$ on the corresponding sampling-with-replacement model. Indeed Siegel–Walfisz modulo $4q$ gives relative error $o(1/H)$ per label. To upper-bound failure probabilities one may include repeated slots. Condition on the initial residue of $p$, so the target is fixed.

Let $D$ count the subproducts at that target. Any nonempty subset has uniform product. Products from any two different nonempty subsets are independent. For disjoint subsets this is immediate. For nested ones use the smaller subset and the difference, and otherwise use two private entries. The empty subset contributes a constant. Thus
$$
 \mathbf E D\ge(2^k-1)/n,\qquad \mathrm{Var}(D)\le 2^k/n .
$$
Chebyshev gives $nD/2^k\ge3/4$ outside probability $O(n/2^k)=o(1)$. This implies the second inequality in (A).

For the first inequality choose $s>0$ small with
$$
 2s+3\log\int_0^1 |\cos(\pi u)|^s\,du<0 .
$$
The derivative at zero is $2-3\log2<0$. Riemann sums retain a fixed negative margin for all sufficiently large character orders. For each such character Markov applied to $w_h^s$ gives probability $O(L^{-2c})$ of retention, for some absolute small $0<c<1$. Only boundedly many characters of the cyclic group have smaller order. Another Markov bound proves the desired size cutoff outside probability $o(1)$. The estimates are uniform in the target, so failures cost $o(\mu)$ in the expected number of candidates.

#### Preventing extra factors from swamping the comparison

Write $B_X=X/L$. For one norm row fix its exact medium set with product $D_0$ and one root per selected prime. Regardless of the sign constraint an upper bound for this configuration is
$$
 \ll B_X e^{-\lambda}/D_0.\tag{C}
$$
In the resulting progression modulo $D_0$, sieve primality of $p$ up to $X^{1/1000}$ and forbid all additional norm roots in $I$. The selected prime reciprocals sum to $o(1)$. This gives (C) by the upper sieve of dimension at most three. For instance the arithmetic large sieve to the square root of the progression length retains a fixed fraction of its denominator Euler product, since the mean log of the unrestricted squarefree index is $\le(3/1000)L+O(1)$ by Mertens. All constants here and in the estimates charged to (C) can be taken independent of small fixed $\alpha$ once $X$ is sufficiently large depending on it.

Let $V=X^{1/10}$. With an added condition $r^j\mid N$ or $r^j\mid x$ at $r\nmid D_0$, $r^j\le V^2$, (C) costs an extra factor $O(1/r^j)$. Indeed there are at most two lifted norm roots or one affine root for odd $r$ coprime to $q$, and the upper sieve omits only $r$. At $r=q$ neither divisibility is possible. At 2 use $p=-q\bmod 2^{j+2}$ for $x$, and $N$ is odd. At $r\mid D_0$ the affine condition is impossible, while $r^j\mid N$ costs $O(1/r^{j-1})$ for the one lift of the chosen root.

For $r\le V$ the first power above $V$ is at most $V^2$. Such divisibility events altogether cost $o(1)$ of (C), by splitting unselected primes at $\sqrt V$ and using $\sum_{r\mid D_0}1/r=o(1)$ for the selected ones. For powers through $V$ the extra copies cost $O(1)$ in total multiplicity relative to (C), by summing $1/r^j$ for $j\ge2$ or $1/r^{j-1}$ at selected primes. Distinct prime divisors outside $I$ through $V$ cost $O(2\alpha H+1)$ by Mertens. Above $V$ only $O(1)$ occurrences are possible. Finally the sum of (C) over all sets and roots is $O(B_X\pi_k)$ by the same elementary symmetric sum estimate as in (B). Markov, together with the medium $x$ count above, now shows that the expected number of candidates violating
$$
 \Omega(N)\le3.15H,\qquad \Omega(x)\le1.3H
$$
is $O_M(\alpha\mu)+o(\mu)$. By the midpoint inequality in the correlation argument, the retained candidates satisfy
$$
 R+1\ge(n/2)\exp(-(2-2\log2)\Omega(N))\gg L^{2-3.15(2-2\log2)} .
$$
The exponent exceeds $0.066$, as required.

#### Deleting completions at the same offset

A dual hit deletes only $q^{o(1)}$ residues of $p$ modulo $q$. Its total cost is $o(\mu)$ by the initial-residue version of (B). Any completion at $x$ requires a prime-occurrence ratio $\prod_{r\mid x} r^{e_r}$ equal to $-1$ or $-p$ modulo $q$, using one exponent in $\{-1,0,1\}$ per occurrence. This follows from the norm note's factorization of the two remaining fractions. Work with $\Omega(x)\le1.3H$. There is a largest prime occurrence $l\ge X^{1/(2H)}$ in $x$. Fix $T=L^6$. There are two cases.

**Different exponents among primes above $T$.** Pick a prime occurrence $r>T$ whose exponent differs from that on $l$ and write $x=url$. Fix a reduced residue for $p$ modulo $q$. For given $u$ there are at most $9\cdot3^{1.3H}$ choices of exponents. Eliminating $l$ using $url\equiv p/4\bmod q$ puts $r$ in at most two classes modulo $q$ per pattern, since the exponent difference is $\pm1$ or $\pm2$. By Brun–Titchmarsh and partial summation the reciprocal sum of primes $T<r\le X$ in each class is $O(H/q)$, as $T\gg q^{2.5}$. For fixed $u,r$, the medium norm roots and the initial residue put $l$ into one progression modulo $D_0 q$, since $\gcd(x,D_0 q)=1$.

The simultaneous primality of $l$ and $p=4url-q$ and avoidance of other medium roots give the upper bound
$$
 \ll \frac{X}{urD_0q}\frac{H^{O(1)}}{L^2}e^{-\lambda}.\tag{D}
$$
Indeed the length parameter is $\gg X^{1/(2H)}/(D_0q)$ for a viable pair. Sieve to $X^{1/(1000H)}$, which contains $I$ eventually. Off primes dividing $2urD_0 q$ the two linear roots are distinct and the norm exclusions add exactly the usual two roots at eligible medium primes, since $q(q+4)$ has no such divisor. Omitting the primes dividing $ur$ costs at worst $H^{O(1)}$ by Mertens (the maximal product is bounded by taking the first $O(L)$ primes). The same large sieve proof as for (C) works with dimension four and the shorter length. This upper bound is valid also with repeated prime occurrences, since we may discard all further equalities between variables.

Summing $1/u$ costs $O(L)$. Summing over all initial residues, exponents, and the indicated classes of $r$ thus costs a fraction
$$
 \ll H^{O(1)}L^{1.3\log 3}/q=o(1)
$$
of (C) per fixed norm configuration. The strict margin $1.3\log3<2$ is useful here.

**All primes above $T$ carry one exponent $e$.** Let $t$ be the part of $x$ supported on primes at most $T$. Then $t\le T^{1.3H}=\exp(O(H^2))$. The tested product has the form $(p/4)^e R_t$, where $R_t$ is a positive rational supported on $t$, with numerator and denominator at most $t^2$. For each $t,e$ there are at most $\tau(t^2)$ possibilities. Write the target as $-p^b$ with $b=0$ or 1. When $e\ne b$ the equation determines at most two reduced residues of $p$ modulo $q$. When $e=b$, $q$ must divide the numerator of $R_t+4^e$, a nonzero integer with $O(1+\log t)$ log size. For fixed $t,e,R_t$ this allows $O(1+H^2)$ primes $q$ in the entire interval.

For each fixed configuration the condition $t\mid x$ multiplies (C) by $O((t/\varphi(t))/t)$ using the progression $p=-q\bmod 4t$ and omitting primes of $t$ in the base sieve. Here $q\nmid t$ is necessary and $t$ has no medium prime factors. Prescribing $p\bmod q$ costs a further $O(1/q)$. The sum of $\tau(t^2)/\varphi(t)$ over $T$-smooth $t$ is $H^{O(1)}$, by the Euler product with local factor $1+3/r+O(1/r^2)$. In the equal-exponent case sum over the allowed $q$ for each $t,R_t$ after bounding the sum of configurations by $O(B_X\pi_k)$ uniformly per $q$. Both costs are $o(\mu)$ in expectation, using $\gg L^2/H$ available primes $q$.

#### Finishing the quantifiers

Outside a relative $O_M(\alpha)+o(1)$ of input primes at least $\mu/4$ candidates survive all deletions, by (B) and Markov. For every sufficiently small fixed $\alpha$ this exceeds $L^{4-3\log3-\epsilon}$ eventually, since $2-I_\alpha\to4-3\log3$. The conclusion in the statement imposes no $\alpha$-dependent condition on the selected lists, because the upper endpoint of $I$ is below $\exp(L/H^3)$ eventually. The constants in the retained-spectrum and multiplicity requirements do not vary with $\alpha$. The upper limit of the exceptional proportion is therefore bounded by $O_M(\alpha)$ for every sufficiently small $\alpha$, proving the assertion.

#### Combining the odd packet and the arithmetic count

**Unconditional separation without prescribed factors.** In the notation of the abundance theorem set $s=\lfloor H^{1/3}\rfloor$, now using the fixed $\alpha=10^{-10}$ in $I$. For all but $o(X/L)$ primes of the same progression, at least
$$
 \frac{2^s}{100H}
$$
primes $L^2<q\le 2L^2$, $q\equiv3\bmod4$, have the following properties simultaneously.

* $(p/q)=-1$, there is no completion at $(p+q)/4$, and the dual test at $(q+1)/4$ misses.
* Use the **first $s$ distinct norm primes in $I$ in increasing numerical order**, each once, and put the entire remaining cofactor in one block. The odd-packet test certifies a Type I triple of gcd $q$ with $\exp(O(H^{2/3}))=L^{o(1)}$ directly sampled signs.
* Even allowing the best grouping or sublist of prime occurrences of the same norm, the individual absolute-tail test needs at least $L^{1.09}$ retained nontrivial terms. The divisors of the entire norm reach a vanishing fraction of the group.

This statement uses a different set of offsets from the preceding many-solutions result. Here we exploit rare alignment of a predetermined short list, with ordinary total factor counts. In the preceding result the list was unusually long. Both assertions hold simultaneously for almost all input primes since the union of the exceptional sets is still negligible.

**First and second moments.** Consider candidates with $(p/q)=-1$ and $b\ne n/2$. Conditional on the negative symbol, the target $-p$ is uniform on the $n/2$ elements of $G$ equal to 3 modulo 4 in the independent model. Omitting $b=n/2$ and all dual hits costs $O(q^{-1+o(1)})$ of these choices. Require between $0.8H$ and $1.1H$ distinct norm factors in $I$. Of the subproducts of the first $s$ of them, require exactly one at $b$ and none at $b+n/2$, all labels modulo $n$. These requirements are used in the proof of supply. The sign procedure itself takes the predetermined blocks and can stop as soon as (Q) holds.

For independent uniform labels and each of the remaining target residues, the probability of the subproduct event is
$$
 (2^s-1)/n+O(4^s/n^2).
$$
Neither target is zero, so the empty subset does not contribute. Each nonempty subset hits $b$ with probability $1/n$. The total overcount and the loss to an opposite hit are bounded by the pairwise independence for distinct nonempty subsets used above. A single subset cannot hit both. The medium-count restriction has probability $1-o(1)$ by the Poisson estimate.

The ordering of the primes needs care. In the independent-list comparison for (B), partition $I$ into $\lceil L^{12}\rceil$ intervals of equal $\log\log$ length. For a single row each interval has drawing probability $(1+O(L^{-20}))/\lceil L^{12}\rceil$, and, given the interval, each accessible label has conditional probability $(1+O(L^{-20}))/n$. This follows by applying Siegel–Walfisz with an arbitrary fixed log saving at both endpoints and partial summation, even after dividing by the interval mass and individual label mass. The probability that two of $O(H)$ draws in either row occupy the same interval is $O(H^2L^{-12})$. Off this event ordering is determined by the intervals alone. Conditional on those intervals the label-law comparison is multiplicative. This additive error and the errors in the proof of (B) are negligible even against the **two-row** probability of order $4^s/L^4$. Consequently, uniformly in the permitted initial residues, the candidate probabilities are $(1+o(1))2^s/n$ conditional on one residue, and $(1+o(1))4^s/(nn')$ for two rows conditional on both residues.

It follows that the number of candidates has mean
$$
 \mu_s\sim\frac{\log2}{8}\frac{2^s}{H}
$$
since $\sum_{q\equiv3\bmod4,\ L^2<q\le2L^2}1/(q-1)\sim(\log2)/(4H)$. Its variance is $o(\mu_s^2)$ by the two-row comparison and $\mu_s\to\infty$. The optional affine row in (B) likewise shows that more than $1.1H$ medium factors of $x$ cost $o(\mu_s)$ in expectation, using the ordered-label comparison conditional on the same initial residues.

**Preserving the rare event under deletions.** Fix $q$, an allowed initial residue modulo $q$, a medium set of the indicated size satisfying the subproduct event, and one root per selected prime. All upper weights (C) now carry an extra factor $1/q$ for this residue. Summed over the allowed sets and roots for each fixed residue, they are
$$
 \ll \frac{B_X}{q}\frac{2^s}{n}.\tag{E}
$$
Indeed $1/D_0\le 1/\varphi(D_0)$, and after summing over root choices the same ordered-list probability bounds apply with Poisson weights. The comparison is uniform in the residue. No additional log loss is incurred.

Use the extra-factor proof in [the quantitative review](../research/reviews/NormAbundance.md#3-replacing-the-first-moment-bound-on-extra-factors) with these weights. The fixed $q$-class is coprime to the auxiliary moduli since neither integer is divisible by $q$. All progression lengths still suffice. With expected loss $o(\mu_s)$ both $\Omega(N)$ and $\Omega(x)$ are at most $1.3H$, using the medium cutoffs $1.1H$ and the extra budget $0.121H$. For mixed exponents (D) already includes the initial congruence. For each such configuration the loss relative to its weight **including** $1/q$ is $O(H^{O(1)} L^{1.3\log3}/q)$ after summing over $u,r$ and patterns. Sum only over the successful configurations as in (E).

For the remaining case of equal exponents on large primes, fix $t,R_t,e$ as above, writing $-p^j$ for the earlier target with $j=0,1$ to avoid confusing this exponent with the label $b$. The condition $t\mid x$ still costs $O(1/\varphi(t))$ in (E). If $e\ne j$ only two initial residues per $q$ are possible. If $e=j$, only $O(1+H^2)$ primes $q$ are possible, even before imposing the subproduct condition. The bound (E) is uniform over all these choices and $n\asymp L^2$. Summing the same smooth-part Euler product as before makes both losses $o(\mu_s)$. This argument preserves the factor $2^s/n$ even where it is much smaller than an unrestricted deletion estimate.

**Certificates.** For each surviving row, complementation across the last block doubles the count at each of the self-opposite centered labels. Hence $C_0=2$, $C_{n/2}=0$. The sign-propagation bound applied with $k=s+1$ proves the upper bound for (Q). For any list having at most $\Omega(N)$ blocks, the necessary individual-tail budget is greater than $n/2^{\Omega(N)+1}-1$, by Parseval as above. Since $2-1.3\log2>1.098$, this exceeds $L^{1.09}$ eventually. Even $2^{\Omega(N)}=o(n)$ bounds the number of available divisors. Chebyshev and Markov leave at least $\mu_s/4$ rows outside an exceptional proportion tending to zero, proving the stated count.

The comparison concerns sign samples under the two specified rules. It makes no assertion that sampling signs is computationally cheaper than enumerating these short subproducts, or that an arbitrary prime must have a suitable short list.

**Finite controls.** Run `python3 -BI scripts/norm_ordered.py`. These primes are too small to test the limiting medium interval meaningfully. The replay instead takes all nonempty prefixes of the distinct primes of each norm in numerical order for eligible $q<200$. It rounds outward, retaining a frequency in case of doubt at the cutoff. It checks the retained-sum condition alone, omitting the asymptotic cardinality cutoff in (A). It tests the packet using the complementary block and verifies the subproducts independently. The middle hard prime passes the retained-sum test at 67 and 131, and the packet with a 16-sample cap at 67. The other two have no such hits below 200. The composite, square and numerator controls are included. It also checks exact aggregate ambiguity by circular autocorrelation at group orders 6, 10, 18 and 30. These tests do not estimate the number of asymptotic exceptions.

**Outcome, January 1 UTC (C3, G).** The pointwise certificates have unconditional families with many different successful gcds per input, and a second separation using a numerically ordered prefix. [Two-row proof and quantitative refinements](../research/reviews/NormAbundance.md) · [Independent finite checks](../research/reviews/NormPackets.md). Two additional readers checked the two-row argument independently. An arbitrary residual input is still uncontrolled. A next test is to seek a deterministic lower bound for the sum of positive odd margins over eligible offsets of one fixed input.

### What the Fourier tests settle

**January 1, 2027 UTC · C3 retrospective.** The [odd packet](#a-determinant-forces-the-next-sign) is a sufficient pointwise certificate. The [arithmetic result](#pointwise-test-and-non-vacuity-theorem) gives many different gcds and many triples per gcd on almost all inputs in the stated progressions. The outstanding issue is the quantifier in the [remaining implication](../research/Remaining.md).

For a residual prime $p=4M+1$, put $q_i=4i-1$ and $x_i=M+i$. One must handle the case where, for **every** $1\le i\le\lfloor\sqrt{M/3}\rfloor$, both of the following sets are empty.
$$
 \{r\in\mathbb Z_{>0}: r\mid i^2,\ q_i\mid p+4r\},\qquad
 \{r\in\mathbb Z_{>0}: r\mid x_i^2,\ q_i\mid x_i+r\}.
$$
A Type I hit at any admissible parameters would then suffice. The two misses at a selected offset in the abundance theorem say nothing about earlier or later successes on that same input.

#### Direct checks on the four reported rows

| Prime $p$ | Offset $q$ | Index $(q+1)/4$ | First Type II index | Divisors of $p^2+4q$ | Smallest target divisor $s$ |
|---:|---:|---:|---:|---:|---:|
| 8803369 | 311 | 78 | 27 | 64 | 9127 |
| 1001547692209 | 67 | 17 | 20 | 4 | 13883603 |
| 100001296903369 | 3191 | 798 | 18 | 72 | 171 |
| 100001296903369 | 6271 | 1568 | 18 | 32 | 3897135763 |

These are the [reported packet offsets](#exact-controls-for-the-packet). There is no assertion of minimality for $q$. At $q=67$ the reported offset even precedes the first Type II hit, but every benchmark prime eventually passes Type II. None exercises the full failure hypothesis.

At $q=6271$ the norm factors as $5\cdot101\cdot487\cdot3897135763\cdot10433869245329$. Its prime factor $3897135763$ already satisfies $s\equiv-p\pmod{4q}$. The **4 versus at least 368** comparison counts sampled signs for two Fourier inequalities on the same list, with a conjugate pair costing one sample. It omits magnitude evaluations. Once the list is factored, direct search has only 32 divisors to check. No runtime advantage follows.

Run the following from the repository root. The first command checks both Type II tests up to the first success. The second enumerates the divisors after computing its certificate and checks the decoded triple. The third checks the sign comparison.

~~~sh
python3 -B scripts/hard_primes.py signature 8803369 1001547692209 100001296903369
python3 -BI scripts/norm_target.py
python3 -BI scripts/norm_packets.py
~~~

#### Where existence enters the proof

* In [the long-list argument](#certifying-one-target-without-translating-the-list), pairwise independence and a variance estimate already give a large actual target count with high probability. The retained sum then certifies a lower bound on this count.
* In [the ordered-list argument](#combining-the-odd-packet-and-the-arithmetic-count), the event being counted already requires exactly one target hit and no opposite hit in a prefix. Sign propagation certifies the resulting positive difference.

Removing sign reconstruction therefore leaves the existence arguments on those families intact. The [quantitative review](../research/reviews/NormAbundance.md) proves a more specific multiplicity statement with a logarithmic saving in the exceptional count. For existence alone the [literature log](../research/Literature.md) reports a stronger exceptional-set bound. Neither estimate precludes a single exceptional prime. The [Lean lemmas](../ESC/NormSigns.lean) check finite implications given the stated hypotheses. The distributional arguments remain on paper.

**Decision.** Keep the certificates and the arithmetic theorems as separate results. For C3, pursue a consequence of full Type II failure that forces a hit or excludes a class of possible exceptions. Merely reducing the sign budget or translating the same missing divisor into new coordinates leaves the open step unchanged. See the [program gate](../PROGRAM.md#the-gate) and [work queue](../WORKQUEUE.md).
