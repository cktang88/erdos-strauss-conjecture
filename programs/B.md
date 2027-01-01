# Program B · Map the barrier

[Program](../PROGRAM.md#b-map-the-barrier) · [Hard primes](../research/HardPrimes.md) · [Dead ends](../research/DeadEnds.md)

**Current role.** Test the hypotheses of [Program C](C.md#the-next-proof-obligation). Identify the exact information a proposed lemma uses. Check whether an apparent counterexample merely has a late Type II hit. The [queue](../WORKQUEUE.md) parks stand-alone census extensions.

| # | Milestone | Status | Kill criterion |
|---|---|---|---|
| B1 | Lean: the two-term divisor criterion, the polynomial bounds $x\le3p/4$, $y\le3p^2/2$, $z\le9p^4/8$, and the sign lemma of [HardPrimes](../research/HardPrimes.md). Prior work to credit: the lemma is Bright–Loughran, Corollary 1.3, which goes back to Yamamoto 1965 ([Literature, December 20](../research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction)) | Parked | — |
| B2 | Pseudo-primes: run the Type I and Type II tests, with $n$ in place of $p$, on non-square composite $n$ in the six Mordell classes below $10^7$. Report those with no coprime solution of either type, and what information distinguishes them from primes | First milestone done (finite). Second milestone, December 21: numerator models with no solution; see the log | — |
| B3 | Hard-prime suite: extend [hard_primes.py](../scripts/hard_primes.py) to search for the latest first Type II index in windows up to $10^{14}$; keep the 20 hardest primes in a table here | Parked | — |
| B4 | From B2: state and prove a barrier theorem of the form "no argument using only X can force a solution". For X = local conditions plus the Brauer–Manin pairing, Bright–Loughran show X cannot *forbid* a solution; a barrier of this form needs an instance, from a model outside the family, where X holds and no solution exists ([Literature, December 20](../research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction)) | December 21 instances unreviewed. [December 31 character test](#december-31-2026--b4-bounded-character-orders-in-a-quickii-row) reviewed. | — |

## Log

Append one entry per round: date, milestone, outcome, reviewer.

### December 14, 2026 · B2, first milestone

*Gate:* if composites behave like primes, what is left is still (D), but the data would give no sign that a proof needs structure only primes have. Type B. *Expected outcome:* no non-square misses. *Kill criterion tested:* C2.

[pseudo_primes.py](../scripts/pseudo_primes.py) runs the residual pipeline (early offsets 3, 7, 11, then the complete QuickII range $3i^2\le M$) with $n$ in place of $p$. Every test is an algebraic identity valid for any $n\equiv1\bmod4$. Each hit is converted to an explicit triple and checked exactly. A **coprime hit** is a Type I or Type II triple in the sense of Elsholtz and Tao: $n$ divides one or two denominators and the others are coprime to $n$. The script reports the first hit and the first coprime hit.

| $n<10^7$ in the six classes | Inputs | No hit | No coprime hit | Latest first coprime QuickII index |
|---|---|---|---|---|
| Primes | 20,513 | 0 | 0 | 27 at 8803369 |
| Non-square composites | 50,195 | 0 | 0 | 40 at $1044241=11\cdot59\cdot1609$ |
| Odd squares | 721 | 219 | 721 | — |

* **Coprime hits: exactly the non-squares.** Every non-square composite has a coprime hit and no odd square has one. The square half is [Elsholtz–Tao, Prop. 1.6](https://arxiv.org/abs/1107.1010): $f_I(n)=f_{II}(n)=0$ for every odd square. The non-square half is finite evidence.
* **Composites are comparable to primes.** The latest first coprime index is 40 for composites, from 2.5 times as many inputs, against 27 for primes. The next latest composites are $163801=11\cdot14891$ at 30 and $6207601=17\cdot37\cdot71\cdot139$ at 27. Without the coprime condition the composite maximum is 18, because a factor shared with $n$, often 11, gives an early hit.
* **Squares that hit at all inherit from a divisor.** Of the 721 squares $k^2$, all 440 with a prime factor $3\bmod4$ in $k$ hit, and so do the 62 others with composite $k$, always with $\gcd(x,n)>1$. The 219 squares with no hit are exactly the $\ell^2$ with $\ell\equiv1\bmod4$ prime.
* **Near-squares are easy.** For $n=mk^2$ with $m\in\{1009,1129,1201,1801,1969,2041\}$, the six smallest squarefree non-squares in the classes, and $11\le k\le3000$ coprime to 210, all 4,110 inputs have a coprime hit. The latest first coprime QuickII index is 9.
* **Pseudo-squares (reviewer's computation, not in a repository script).** Non-square $n=pp'$ with $p'\equiv p\bmod4\prod_{\ell\le B}\ell$, so $(\ell/n)=1$ for every prime $\ell\le B$: for $B=29,47,71,101$, six inputs each up to about $10^{43}$, all 24 have a coprime hit, 22 at an early offset and two at QuickII index 4 and 5. In $[10^{10},10^{10}+5\cdot10^8)$, among inputs that are squares modulo every prime up to 47, 254 primes reach index 17 at most and 574 non-square composites reach 19, all with coprime hits. A Jacobi symbol trivial on small primes does not delay the pipeline, as [HardPrimes](../research/HardPrimes.md) predicts: the obstruction runs through the prime factors of $M+i$.

**Conclusion (finite evidence).** For coprime hits, the line between success and failure below $10^7$ is whether $n$ is a square, equivalently whether the Jacobi symbol $(\cdot/n)$ is principal. It is not whether $n$ is prime. This triggers the kill criterion of [C2](C.md). The data give no sign that a proof needs structure that only primes have; this is a heuristic, not a theorem. Read this way, the target is: a nonprincipal real character modulo $n$ forces a coprime solution. That sentence is type D on its own. It is recorded as the boundary that any program C mechanism must respect: positive at every non-square, zero at every odd square.

*Reviewer:* independent agent, December 14 ([report](../research/reviews/B2.md)). Confirmed the identities (12,850,373 fired tests below $2\cdot10^5$, all valid), the table and the counts. Corrections applied: the script now checks coprimality, as B2 requires; the composite maximum is 40, not 18; the misses among squares are the $\ell^2$ with $\ell\equiv1\bmod4$, not all prime squares; Prop. 1.6 concerns coprime solutions only; the inference about proofs is a heuristic.

### December 21, 2026 · B2 second milestone and B4: numerator models

*Gate:* if a family of inputs passes every local and sign condition and still has no solution, what is left at a residual prime is unchanged, but any argument that also applies to that family is refuted. Type B. *Expected outcome:* such inputs exist among Schinzel's numerators. *Kill criterion:* none.

**The models.** For a prime $p$ and $j\ge1$, $4j/p=1/x+1/y+1/z$ in positive integers exactly when $4/p$ has a solution with all three denominators divisible by $j$ (divide by $j$). So numerator $4j$ is a sub-problem of the equation at the same prime. Unlike the squares and composites of the first milestone, these inputs are primes, and many have no solution.

| $j$ | Numerator | Primes $p<2\cdot10^7$ with no solution | Largest |
|---:|---:|---:|---:|
| 1 | 4 | 0 | — |
| 2 | 8 | 5 | 241 |
| 3 | 12 | 20 | 12241 |
| 4 | 16 | 35 | 83449 |
| 5 | 20 | 61 | 2763601 |
| 6 | 24 | 152 | 620929 |
| 7 | 28 | 154 | 1532161 |
| 8 | 32 | 258 | 3991681 |
| 9 | 36 | 478 | 11892169 (range-limited) |
| 10 | 40 | 550 | 10480009 (range-limited) |

Computation: [numerator_fails.c](../scripts/numerator_fails.c), complete search over $p/m<x\le3p/m$. [numerator_controls.py](../scripts/numerator_controls.py) reproduces the lists below 3000 for numerators 4 to 20 with independent code and, with `--big`, re-checks 12/12241, 16/83449 and 20/2763601 exhaustively. Numerators 5, 6 and 7 have no failing prime below $2\cdot10^7$.

* **They sit where the equation is hard.** For numerator 12 every failing prime above 37 is $1\bmod24$, and the list contains 1129 and 2521, two of the smallest primes in the six Mordell classes. So $4/1129$ and $4/2521$ have solutions, but none with all denominators divisible by 3.
* **Margin at a hard prime.** At 8803369 the sub-problem is solvable for every $2\le j\le29$ and first fails at $j=30$.

**Prior work.** The lists for numerators up to 15 are in [Pomerance and Weingartner, *Exceptions to the Erdős–Straus–Schinzel conjecture*](https://arxiv.org/abs/2511.16817) (Table 1: for 8 the exceptions 1, 2, 3, 11, 17, 131, 241 up to $10^{13}$; for 12 the largest is 12241). Their Theorem 1.1: any threshold $n_m$ beyond which $m/n$ is always solvable is at least $\exp(m^{1/3+o(1)})$. Theorem 1.2: for $m\ge6.52\cdot10^9$ some prime in $(m^2,2m^2)$ has no solution. Read through a fetch tool; proofs not checked. The repository had not recorded this paper. Not claimed as new here: the lists. What is added: reading numerator $4j$ as a restriction of the same equation, the lists for 16 to 40, and the Brauer–Manin statement below.

**B4, a barrier with witnesses (paper argument, instances checked by the script).** Let $X$ be: an integral point at every prime, a positive real point, and the Brauer–Manin pairing. $X$ holds and no solution exists at $(4j,p)=(8,11),(8,17),(8,241),(12,73),(12,1129),(12,2521),(12,12241),(16,2521),(16,83449),(20,2521),(20,2763601)$.

*Proof.* Scaling $u\mapsto\lambda u$ identifies all the surfaces $m\,u_1u_2u_3=n(u_1u_2+u_1u_3+u_2u_3)$ over $\mathbb Q$ and fixes the quaternion algebra $\mathcal A=(-u_1/u_3,-u_2/u_3)$, which generates the Brauer group modulo constants ([Bright–Loughran](https://arxiv.org/abs/1908.02526), Theorem 1.6). At a point with nonzero coordinates the local invariant of $\mathcal A$ is the Hilbert symbol. At a positive real point it is $-1$. Take a signed integer solution $P$ with nonzero coordinates, for instance $(1,-4,-44)$ for $8/11$; by reciprocity its symbols multiply to 1. For $n$ an odd prime not dividing $m$ and an $n$-adic unit $a$, the point $(a,\ na/(ma+n(a-1)),\ -1)$ is integral at $n$ with second coordinate of valuation one, so its symbol at $n$ is the Legendre symbol of $a$ and takes both values. Use a positive real point, $P$ at every prime other than $n$, and at $n$ the local point whose symbol makes the product 1. That adelic point is in the Brauer–Manin set, and the search shows no positive integer solution. $\square$

Multiplying by $j$ puts these adelic points on the surface for $4/p$ itself with every coordinate divisible by $j$. So they are explicit failures of strong approximation for positive integer points on the Erdős–Straus surface at $p=1129$, 2521 and 2763601 that the Brauer–Manin obstruction does not explain. Bright–Loughran's Theorem 1.9 proves such failures exist without exhibiting one.

**What the models lack.** Only the freedom to use a denominator prime to $j$. Every local, sign and reciprocity input of this repository is the same for $4/p$ and for its restriction to denominators divisible by $j$.

**Consequences.**
1. **A control for every proposal.** Replace 4 by $4j$, or equivalently require $j$ to divide every denominator, and evaluate the mechanism at $(8,241)$, $(12,1129)$, $(12,2521)$, $(12,12241)$, $(16,83449)$ and $(20,2763601)$. A mechanism that still produces a solution there is refuted. This applies to every type G or X proposal and to the candidates of C1: a positivity identity that holds uniformly in $j$ must vanish at these pairs.
2. **Size alone cannot be the reason.** By Pomerance–Weingartner an argument that works for every numerator once $p$ exceeds a polynomial in the numerator proves a false statement. A proof has to use something special to 4, or to small numerators (5, 6 and 7 show no exception).
3. **A proof must see the residue of the solution.** At 1129 and 2521 every solution has a denominator prime to 3; at 2763601, one prime to 5. An argument blind to the class of the denominators modulo small primes cannot work.

*Reviewer:* not yet reviewed (the user asked for speed on December 21). The exhaustive re-check of the three largest controls and the Brauer–Manin instances run in the script. `scripts/check.sh` was not run: no Lean toolchain in the workspace.

### December 31, 2026 · B4, bounded character orders in a QuickII row

**Gate (B).** Even if one divisor in each test matches its target under every character of order at most a growing power of $p$, one must still choose a row with a divisor in the full class.

**Expected outcome.** Exhibit many false positives among prime moduli in the QuickII range, conditionally for every sufficiently large $p$ and unconditionally for almost all $p$. The initial plan used Dirichlet GRH and would have left only the trivial and quadratic characters. To require polynomially many characters the pointwise proof below uses Dedekind GRH. **Kill criterion.** Drop any exponent for which we cannot prove there are more passing rows than exact hits, or if the construction leaves the QuickII range. This tests individual rows and does not assume, or try to produce, failure of all rows.

**Outcome (paper argument).** Matching the target under polynomially many distinct characters, including nonquadratic ones, can fail to give an exact match in the same row. Fix $0<a<b$. For a prime $p=4M+1$ call a row $q=4i-1$ admissible when $3i^2\le M$, $i>0$ and $q$ is prime. Both [QuickII tests](../ESC/Transfer.lean#L19-L26) ask for the same target
$$
 c=-p/4=-(M+i)\quad\text{in } \mathbb F_q^\times,
$$
with divisors $r$ of $i^2$ and $(M+i)^2$, respectively. Both sets consist of units modulo $q$ since $4i=q+1$ and $4(M+i)=p+q$.

**Claim.** For $P\le p\le 2P$, at least $\gg_{a,b} P^{1/2-a}/\log^3 P$ distinct admissible rows have **all** of these properties, with the qualifications below.

1. There are at least $P^a$ different multiplicative characters modulo $q$ of order at most $p^b$.
2. The **same divisor** $r=1$ in both sets satisfies $\chi(r)=\chi(c)$ for **every** such character.
3. Neither set contains a divisor congruent to $c$ modulo $q$.

The qualifications are as follows, for sufficiently large $P$.

* **Unconditional.** If $a+2b<1/4$, there are at most $O_{a,b}(P^{1/2+a}\log^3 P)$ exceptional primes in the interval.
* **Assuming GRH for Dedekind zeta functions.** If $a+b<1/8$, there are no exceptions. For example $a=1/20,\ b=1/15$ gives $\gg P^{9/20}/\log^3 P$ rows. This input is claimed in [OpenAI family 389, II](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex#L22786-L22797) and [VII](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L191-L202) in rank one. It already appears in the December 11 release. No external formalization was replayed. No GRH premise enters the first assertion or the project's Lean results.

This is a bound on the **orders** of characters. Every nontrivial one here has conductor $q$. A projected match in a row cannot by itself certify a hit there. The claim does not exclude exploiting other information about that row, imposing a rule that selects special rows, or using simultaneous failure of all rows. The unconditional exception bound is absolute, with no density claim inside any thin subset such as the residual primes.

#### Proof

**How many rows can succeed?** By [Elsholtz–Tao, Proposition 1.7](https://arxiv.org/html/1107.1010v6#S1.SS7), $f_{\rm II}(p)\ll p^{2/5+O(1/\log\log p)}$. To see why this applies to both tests, use [the transfer](../ESC/Transfer.lean) and [the certificate](../ESC/CrossShift.lean#L16-L69). For the first test put $j=i$ and $u=(M+i+r)/q$. Then $0<u\le M$ since $r\le i^2$ and $3i^2\le M$. For the second test put $u=i$ and $j=(M+i+r)/q$. In both cases
$$
 4uj=M+u+j+r,\qquad r\mid j^2.
$$
For the divisibility in the second test, use $qj=M+i+r$, $r\mid (M+i)^2$ and $(r,q)=1$. The balance implies $r\mid (M+u)j$, by multiplying $(4u-1)j=M+u+r$ by $j$. With $k=(M+u)j/r$, we have
$$
 \frac4p-\frac1{M+u}=\frac{4u-1}{p(M+u)}
    =\frac{M+u+r}{pj(M+u)}=\frac1{pj}+\frac1{pk}.
$$
Since $0<M+u<p$, the solution is Type II. A triple fixes $u$ and at most two possible $j$, hence determines at most three row indices. There are at most $P^{2/5+o(1)}$ successful rows. In both asserted ranges $a<1/10$, so we may discard them after proving the lower bound for properties 1–2.

**Choice of rows.** Write $Q=\sqrt P/4$, $H=P^a$, $z=2(2P)^b$. Take primes $h\in[H,2H]$ and $t=2h$. Seek primes $Q<q<3Q$ such that
$$
 q-1=t m,\quad m\text{ has no prime divisor below }z,\qquad c\in(\mathbb F_q^\times)^t .
$$
Then $m$ is odd, so $q\equiv3\bmod4$, and $i=(q+1)/4$ satisfies $3i^2\le M$. Different $h$ give disjoint rows because $2H<z$. For large $P$ we have $t\le p^b<z$. By cyclicity the characters of order at most $p^b$ are exactly the $t$ characters of order dividing $t$. All are trivial on $c$. This proves properties 1–2.

**Sieve used below.** We apply the standard dimension-one lower-bound linear sieve (Rosser–Iwaniec). For nonnegative weights on $m$, suppose the weight with $d\mid m$ is $Xg(d)+R_d$ for squarefree $d\le D$. Take $D=P^\delta$ with $\delta>2b$ fixed. The lower bound for the weight with all prime factors at least $z$ is
$$
 \gg X/\log z\quad\text{up to subtraction of } \sum_{d\le D,\ d\ {\rm squarefree}} |R_d|.
$$
Indeed the lower sieve function is positive for $\log D/\log z>2$ bounded away from 2. In both applications
$$
 g(d)=\frac{\varphi(t)}{\varphi(td)},\qquad
 g(\ell)=\begin{cases}1/\ell&\ell\mid t,\\1/(\ell-1)&\ell\nmid t.\end{cases}
$$
This is multiplicative on squarefree $d$ and $g(2)=1/2$. Uniformly in $h$, the product of $(1-g(\ell))^{-1}$ over $w\le\ell<z$ is at most $(\log z/\log w)(1+O(1/\log w))$ for $2\le w<z$, by Mertens' theorem and $g(\ell)=1/\ell+O(\ell^{-2})$. The full product is comparable to $\log z$.

**Unconditional supply.** First omit the power condition on $c$. Choose $2b<\delta<1/4-a$. For each $h$, the weight (one per prime $q$) with $d\mid m$ is the count of primes $1\bmod td$ in the interval. Take $X=(\operatorname{Li}(3Q)-\operatorname{Li}(Q))/\varphi(t)$. The sum of $|R_d|$ over both $d,h$ is $\ll_A Q/(\log Q)^A$ for any fixed $A$ by Bombieri–Vinogradov for primes in arithmetic progressions. Indeed $td\le4HD\ll Q^{1/2-\eta}$ for some $\eta>0$, and each modulus has $O_a(1)$ representations since its distinct prime factors $h$ are at least $P^a$. The prime number theorem gives $\gg H/\log H$ choices of $h$. Summing the sieve bound gives a set $\mathcal Q$ of $\gg Q/\log^3 P$ primes $q$, each with a unique $t=t_q$.

For integers $P\le n\le2P$ let $N(n)$ count those $q\in\mathcal Q$ for which $-n/4$ is a nonzero $t_q$-th power. Extend all characters by zero at multiples of $q$. Put $S=\sum_{q\in\mathcal Q}1/t_q\gg Q/(H\log^3P)$. Orthogonality gives
$$
 N(n)= S-\sum_{\substack{q\in\mathcal Q\\ q\mid n}}\frac1{t_q}
   +\sum_{q\in\mathcal Q}\frac1{t_q}
             \sum_{\substack{\chi^{t_q}=1\\\chi\ne1}}\chi(-1/4)\chi(n).
$$
The subtraction is $O(1)$ since $q>Q$. Every character in the last sum is primitive. By the dual multiplicative large sieve, its sum of squared absolute values over $n$ is
$$
 \ll (P+(3Q)^2)\sum_{q\in\mathcal Q}\frac{t_q-1}{t_q^2}\ll PS.
$$
Hence $N(n)\ge S/2$ except for $O(P/S)$ integers. Restricting to the primes in question and discarding successful rows proves the unconditional statement.

**Conditional supply for each input.** Now choose $2b<\delta<1/4-2a$. For each $h,d$ as above, let
$$
 K=\mathbb Q(\zeta_{td}),\qquad L=K\big((-p/4)^{1/t}\big),\qquad n_L=[L:\mathbb Q]=t\varphi(td).
$$
The degree follows by Eisenstein at a prime above $p$, unramified since $p\nmid td$. The extension $L/\mathbb Q$ is Galois. Away from $2ptd$, a prime splits completely exactly when it is $1\bmod td$ and $-p/4$ is a $t$-th power modulo it. No prime in our band divides $2ptd$ for large $P$.

The uniform discriminant estimate needed here is $\log|\Delta_L|/n_L\ll\log P$. The cyclotomic part satisfies $|\Delta_K|^{1/[K:\mathbb Q]}\le td$. For the relative discriminant use the power basis of the radical away from 2 and of its inverse above 2. These bases are integral at the respective places. The polynomial discriminants give
$$
 N_{K/\mathbb Q}(\mathfrak d_{L/K})\le
       (t^t(4p)^{t-1})^{[K:\mathbb Q]},
$$
which proves the estimate by the tower formula.

Give each prime $q$ weight $\log q$ times the triangular function of height 1 on $[Q,3Q]$ peaking at $2Q$. Under Dedekind GRH the weighted sum over completely split primes is
$$
 \frac Q{n_L}+O(\sqrt Q\log P).
$$
Indeed use [Grenié–Molteni, Theorem 1.1](https://arxiv.org/html/1312.4465#S1.Thmtheorem1) for the integrated prime ideal sum $\psi_L^{(1)}$ at $3Q,2Q,Q$ with coefficients $1,-2,1$, dividing by $Qn_L$. Its quadratic main term yields $Q/n_L$ and the stated discriminant bound controls the error. A degree-one prime above an unramified rational prime occurs exactly at complete splitting and then with multiplicity $n_L$. Prime powers and terms of residue degree at least two contribute $O(\sqrt Q\log Q)$ after normalization, by summing over rational primes at most $\sqrt{3Q}$.

Apply the sieve to these weights with $X=Q/(t\varphi(t))$. For each $h$ the error $O(D\sqrt Q\log P)$ is $o(Q/(H^2\log P))$ by the choice of $\delta$. Thus each $h$ gives $\gg Q/(H^2\log^2P)$ rows after removing the weights. Sum over $h$ and discard the successful rows as before. $\square$

#### Finite controls

[Replay](../scripts/character_orders.py) with `python3 -B scripts/character_orders.py`. At each hard prime these actual rows miss in both tests. Here $q-1=tm$, $m$ is prime and $c^m=1$ modulo $q$. The table uses the finite cutoff **order less than $m$**. This cutoff is independent of the asymptotic exponents. The script enumerates the residues of all divisors of both squares.

| $p$ | $i$ | $q$ | $c$ | Characters $t$ | First omitted order $m$ |
|---:|---:|---:|---:|---:|---:|
| 8803369 | 447 | 1787 | 295 | 38 | 47 |
| 1001547692209 | 71190 | 284759 | 170663 | 346 | 823 |
| 100001296903369 | 1624077 | 6496307 | 3542118 | 1934 | 3359 |

All three primes already have earlier Type II hits. At 8803369, $i=11$ also gives a false positive, **before** the first hit at 27. There $q=43$, $c=16$, $t=6$ and $m=7$.

The same row check gives false positives on the nonsquare composite controls 1044241 and 6207601. For a square input and $q$ coprime to it, even the quadratic character separates the target from 1 because $q\equiv3\bmod4$. The script checks the square $2521^2$. At the numerator-control primes 2521, 83449 and 2763601 there are already false positives at numerator 4. The [numerator replay](../scripts/numerator_controls.py) with `--big` separately confirms the recorded failures at $8/241$, $12/1129$, $12/2521$, $12/12241$, $16/83449$ and $20/2763601$. The projected test makes no claim about the additional requirement that every denominator be divisible by $j$.

**Reviewer.** [Independent review](../research/reviews/B4Characters.md) of the paper implications. The review clarified the conditional hypothesis and the conversion to Type II. No change to any Lean theorem.
