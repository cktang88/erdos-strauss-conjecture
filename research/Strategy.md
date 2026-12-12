# Can solutions at multiples force one at a prime?

December 12, 2026 UTC. [Lean proofs](../ESC/Amplify.lean) · [The open implication](Pointwise.md) · [Two-row transfer](Transfer.md)

**Recommendation.** Prioritize a transfer between genuinely different divisor conditions at the same input. A solution at $mp$ that can be divided term by term by $m$ looks like an opportunity to exploit many inputs. For the Type II sieve it gives exactly the original congruence, often counted many times. Below I quantify the loss for this attempt, and rule out one way to repair a failed division. This does not rule out transferring a solution by changing both remaining denominators.

## What the latest sources give

I searched arXiv by subject and title, OpenAlex, DataCite and GitHub, including recent Lean and Jupyter repositories. These are selective checks. No new universal proof emerged. The most relevant comparison is between three distinct outputs.

* [Trybushnyi's v2, December 8, Lemma 2.1 and §1.2](https://arxiv.org/abs/2611.14167v2) counts integers missing sieve classes using a truncated inclusion–exclusion. Its scales have total mass of order $L^3$ for fixed numerator 4 and cost of order $L$ bits per event. The [v3 Lean archive](https://doi.org/10.5281/zenodo.24976623) matches the SHA-256 in the paper. I inspected `ImprovedStatementAudit.lean`, in particular the exceptional-count definition and Theorem 1.1. The linked GitHub repository API and raw README returned HTTP 404 during this scan. I did not build this external archive.
* [Liu, §3.1](https://doi.org/10.5281/zenodo.24885114) considers **indices** of polynomial sequences, a promising direction because a fixed $p$ permits the linear sequence $F(m)=pm$. The small-offset assertion for inputs free of small prime factors asks that the first denominator be coprime to the input in Type II. This already precludes division by $m>1$. The unrestricted existence result allows arbitrary denominators, without forcing the divisibility we need.
* [Adeel-19U's December 12 revision](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/Challenge.lean#L158) excludes specific residue classes. [Pasky's December 5 AI research log](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/STATUS.md) distinguishes almost-all estimates and relaxations from integral pointwise results. The [notebook and AI-audit checks](ClaimsUpdate.md) concern finite ranges and restricted congruences. Our [current reduction](Pointwise.md) keeps necessity at each residual prime. Its additional restrictions have yet to force a witness.

## A uniform bound on transferable multipliers

For $n=mp$, $i>0$ and $q=4i-1$, consider the dual event

$$r\mid i^2,\qquad q\mid n+4r.$$

This covers Trybushnyi's classes at $K=4$ by setting $i=acd$, $r=a^2d$ in his notation. In the local namespace `ESC.Amplify`, `Event.realize` gives positive $x,k$ with

$$qx=mpi+r,\qquad xi=rk,\qquad \frac4{mp}=\frac1x+\frac1{mpi}+\frac1{mpk}.$$

The last identity is checked in cleared form. The property $m\mid x$ holds precisely when $m\mid r$ by `scale_iff`. One direction follows by subtraction. In the other, $m\mid r\mid i^2$ implies $(m,q)=1$, so cancel $q$.

In particular, for any $p$ and any cutoff $H$, the number of distinct $m$ for which some such solution through $i\le H$ divides term by term is at most

$$\sum_{b=1}^H\left\lfloor\frac Hb\right\rfloor\le H(1+\log H)\quad(H\ge1).$$

The first inequality is `card_scaled`. The second uses the integral bound for the harmonic sum. Indeed $m\mid i^2$ means $m=ab^2$ with $ab\mid i$: take $g=(m,i)$, $b=m/g$ and use $(b,i/g)=1$ to get $b\mid g$, then $a=g/b$. Conversely $ab^2\mid(ab)^2$. Thus `mem_candidates_iff` characterizes the full set of **possible** multipliers before testing any congruence.

For example, among the first $R$ multipliers, choosing $H=\lfloor\exp(C(\log R)^{1/4})\rfloor$ for any fixed $C>0$ leaves a fraction at most $R^{-1+o(1)}$ even eligible. This is a bound on transferable witnesses even if **every** multiple is solvable. It requires no estimate on the number of failures. The analogous obstruction for a prescribed first denominator $x=(mp+t)/4$ is immediate from $m\mid x\Rightarrow m\mid t$.

## Exact duplication and a second-moment calculation

Write $r=mc$. For $i>0$, `lift_iff` says exactly

$$\operatorname{Event}(mp,i,mc)\iff \operatorname{Event}(p,i,c)\ \land\ m\mid i^2/c.$$

Cancellation again uses $(m,4i-1)=1$. By `quickII_of_scaled`, for prime $p=4M+1$ with $3\mid M$, any directly transferable hit at **any** index forces `QuickII M`. Thus an assumed failure of both short rows excludes every such lift. This statement concerns the specified events, not all solutions at composite inputs.

Here is the price of counting all copies in a second moment. Work with a uniformly distributed **integer** input over a full common period for $1\le i\le H$. Each labelled base congruence $(i,c)$ with $c\mid i^2$ has probability $1/(4i-1)$. Its number of multiplier copies, including 1, is $w=\tau(i^2/c)$. Write

$$A_j=\sum_{i\le H}\frac{1}{4i-1}\sum_{c\mid i^2}\tau(i^2/c)^j\quad(j=0,1,2).$$

For the count $Z$ of all copies, $\mathbb E Z=A_1$ and $\mathbb E Z^2\ge A_2$ from identical labels alone. The three orders as $H\to\infty$ are

$$A_0\asymp(\log H)^3,\qquad A_1\asymp(\log H)^6,\qquad A_2\asymp(\log H)^{14}.$$

To see this, the inner function $f_j$ is multiplicative, with $f_j(\ell^a)=\sum_{t=1}^{2a+1}t^j$ at prime powers. Its prime value $k$ is respectively 3, 6, 14. The series for $f_j$ factors as $\zeta(s)^k G_j(s)$, where the local factors of $G_j$ are $1+O_j(\ell^{-2\Re s})$ uniformly for $\Re s\ge 3/4$. This follows by cancelling the first coefficient and bounding the polynomially growing tail absolutely. In particular the coefficients $g_j$ of $G_j$ satisfy $\sum |g_j(n)|/n<\infty$ and $G_j(1)>0$. For the ordered $k$-factor divisor function $\tau_k$,

$$\sum_{n\le X}\tau_k(n)/n\sim(\log X)^k/k!$$

by induction, summing the last variable against $1/n$ and comparing the decreasing integrand with its integral. Convolve with $g_j$ and use dominated convergence to obtain the positive leading constant $G_j(1)/k!$ with denominator $i$. Comparing $4i-1$ with $i$ gives the displayed orders.

Consequently the ratio $(\mathbb E Z)^2/\mathbb E Z^2$ used for a lower bound on hit probability is at most $A_1^2/A_2\ll(\log H)^{-2}$. This is a ceiling on this **lower-bound method**, not an upper bound on hit probability. More generally, give the copies arbitrary nonnegative weights and let $W_{i,c}$ be their total per label. With $q_i=4i-1$, Cauchy–Schwarz gives

$$\left(\sum W_{i,c}/q_i\right)^2\le A_0\sum W_{i,c}^2/q_i.$$

Thus the ratio of squared mean to this diagonal contribution is at most the original cubic mass. Uniform total weight per label attains this last inequality. This calculation uses no independence, and makes no claim about optimality for other sieve weights or for prime sampling. The asymptotic calculation is outside Lean.

## Can one repair an indivisible denominator?

After multiplying the representation by $m$, try splitting $m/x$ as $t/x+e/x$ with $t\mid x$ and $e=m-t>0$. Keep $1/(pk)$ unchanged and absorb $e/x$ into $1/(pi)$ to form one unit fraction $1/y$. This is impossible for prime $p$ and $0<i<p$, by `no_single_merge`.

Indeed $p\nmid x$ follows from $qx=mpi+r$ and $r\mid i^2$. The equation $xpi=y(x+epi)$ then forces $y=pj$. After cancellation, $x(i-j)=epij>0$, so $0<i-j<p$ while $p\mid i-j$, a contradiction.

**Next test.** A multiplier argument must use more structure than direct division or this one-term repair. For example, retaining $t/x$ but changing both indices to $j,l$ requires $x(ik(j+l)-jl(i+k))=epijkl$. The parenthesis must be positive and divisible by $p$ when $i<p$. Check that constraint before attempting a distribution estimate. For the main campaign I would first seek a deterministic transfer across different pairs in [the pointwise problem](Pointwise.md). The multiplier calculations supply a way to reject transfers that only duplicate old events.
