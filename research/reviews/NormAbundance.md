# Review of sparse signed certificates at many gcds

**Verdict.** The [C3 abundance theorem](../../programs/C.md#january-1-2027-utc--c3-sparse-signed-certificates-at-many-gcds) passes independent paper review. I checked the pointwise test, the two-row probabilities, and the removal of other successes at the same offset. The argument uses the classical Bombieri–Vinogradov theorem, Siegel–Walfisz, the upper sieve, Brun–Titchmarsh and Mertens estimates. No GRH assumption is needed. The claim concerns almost all primes in each fixed progression. It gives no implication for a single prime left after other tests.

In fact the exceptional set admits a power saving in $L=\log X$, as proved below. For each fixed $\epsilon>0$ and fixed progression as in the theorem, take
$$
 c=10^{-4}.
$$
Then **at most** $O_{M,\epsilon}(X/L^{1+c})$ input primes fail the conclusion, and each certified offset still needs at most $(q-1)L^{-c}$ signed terms. The exponent $c$ is absolute. The starting threshold and constants are allowed to depend on $\epsilon,M$ and need not be effective. I use the notebook notation, including $H=\log L$, $k=\lceil3H\rceil$, $n=q-1$, and the estimates (A)–(D).

## 1. Precision of the candidate count

Fix $\alpha=\min(\epsilon/20,10^{-10})$. For large $X$, the initial congruence moduli $M,q,q'$ are pairwise coprime. The two rows of norm roots at $r\in I$ are disjoint, since $r>4|q-q'|$. Zeros of $p+q$ avoid both norm rows because $r>q^2+4\max(q,q')$. Thus all the marked roots are distinct restricted unit classes. In particular the affine row for $x$ can be included without losing the cost of requiring the rare norm set.

Here are details for tracking errors relative to the rare event, where an unquantified error among all primes would be insufficient.

* Use the version of Bombieri–Vinogradov for prime counts on $(X,2X]$ with the maximum discrepancy over reduced classes for each modulus. For each specified list and truncation level the moduli are at most $Mqq'\exp(O(H L^{1-\alpha}))=X^{o(1)}$. Given a squarefree product beyond the fixed modulus, each prime can be assigned to one of a bounded number of marked roles and roots, giving at most $C^{O(H)}=L^{O(1)}$ representations. This uses **unordered** lists. The initial classes cost at most $O(L^4)$ more. Thus arbitrary fixed powers of $L$ can be saved after summing discrepancies, even if subsequently conditioning on a particular initial residue, which costs only another fixed power.
* In the independent model one can bound the total omitted Bonferroni error over the short lists by $e^{4H}(4H)^j/j!$ at $j\ge200H$. Stirling bounds this by $O(L^{-100})$. Excluding the chosen primes from the avoidance product costs $O(H/\min I)$ in its logarithm. The sum of squared local probabilities is $O(1/\min I)$. For $O(H)$ draws, repetitions likewise cost less than any fixed negative power of $L$ because the maximal atom is $O(1/(H\min I))$. Siegel–Walfisz followed by partial summation gives the required estimates for the means and relative label errors with any fixed log saving, since $4q\ll(\log\min I)^{2/\alpha}$.
* Consequently (B) holds with relative $O_{M,\alpha}(L^{-10})$ errors. Indeed $\pi_k=L^{-I_\alpha+o(1)}$ with $I_\alpha<1.30$, so even an additive $O(L^{-30})$ is ample for two rows. The same comparison supplies upper bounds for arbitrary bad subfamilies of labels. The total probability of $E_q$ minus the joint mass through $\lfloor1.1H\rfloor$ entries in the affine row gives an affine overflow probability relative to $E_q$ of $O(L^{-0.004})$, by $1.1\log(1.1)-0.1>0.0048$ and $\lambda\le H$.

With $\mu=\mathbf E Z=L^{2-I_\alpha+o(1)}$ we have $\mu\ge L^{0.70}$ eventually, and
$$
 \operatorname{Var}Z\ll \mu + L^{-10}\mu^2 .
$$
The chance that $Z<\mu/2$ is $O(L^{-0.70})$. Since $I_\alpha-I_0=-3\log(1-2\alpha)-2\alpha\le5\alpha$, $\mu/4$ exceeds $L^{4-3\log3-\epsilon}$ eventually. The upper cutoff $\exp(L^{1-\alpha})$ fits below $\exp(L/H^3)$ for each fixed $\epsilon$.

## 2. Pointwise multiplicity and sign budget

For a fixed input residue the target is fixed. Two distinct nonempty subsets give independent uniform group products. For nested subsets use the smaller product and the product on the difference. In the remaining cases use one entry private to each subset, conditional on all other entries. The empty product contributes a constant. Thus the normalized count falls below $3/4$ with probability $O(n/2^k)=O(L^{-0.079})$. The omitted frequencies have total magnitude at most $1/4$, so the retained sum including the constant is at least $1/2$ on the complementary event. Conversely a retained sum at least $1/2$ assures $2^k/(4n)$ hits. This exceeds $L^{0.07}$ since $3\log 2-2>0.0794$. The factors are distinct, and products are at most $X^{o(1)}$, precluding complement duplication. In the norm decoder the two denominators prime to $p$ recover the unordered complementary divisor pair. The common gcd is $q$, so different offsets count distinct triples.

A numerical exponent for the retained set follows without floating-point assumptions. Put $Y=\log|\cos(\pi u)|$ under Lebesgue probability on $[0,1]$. Then $\mathbf E Y=-\log2$ and $\mathbf E Y^2=(\log2)^2+\pi^2/12$ by the first two derivatives of the beta integral for $\mathbf E e^{sY}$ at zero. Since $Y\le0$, for $s=1/50$,
$$
 2s+3\log\mathbf E e^{sY}
 \le (2-3\log2)s + \tfrac32((\log2)^2+\pi^2/12)s^2
 <-0.0008.
$$
For instance $0.69314<\log2<0.69315$ and $\pi<3.142$ suffice. For all sufficiently large character orders the uniform grid gives an upper bound $-0.00075$ by convergence of Riemann sums. Each such character is retained with probability at most $(4n)^s(\mathbf E_{\rm grid} e^{sY})^k\ll L^{-0.00075}$. There are boundedly many characters of smaller order because the group is cyclic. Markov at $nL^{-c}$ gives failure probability $O(L^{-0.00065})$.

## 3. Replacing the first-moment bound on extra factors

The first-moment deletion in the notebook suffices for its qualitative conclusion. For the quantitative version work above a fixed exact medium set and chosen roots, with product $D_0$, using the **upper weight** $U=B_Xe^{-\lambda}/D_0$ of (C). All estimates here are relative to this weight. There is no use of a lower bound for primes in an individual progression.

Set $W=X^{100/H}$ and $j=\lfloor H/2000\rfloor$. Eventually $I$ lies below $W$ and $W<X^{1/10}$. Occurrences above $W$ contribute at most $0.021H$ to either integer, since $N\le5X^2$ and $x<X$. Repeated occurrences of primes already in $D_0$ have weight $\ll U\sum_{r\mid D_0}1/r$ by lifting a prescribed simple root once. This decays faster than any negative log power relative to $U$. No such prime divides $x$.

For extra congruences with modulus $b\le X^{1/10}$ coprime to $D_0$, the proof of (C) still works, since the new progression length is at least $X^{0.89}$ eventually. For each $r^a\Vert b$, requiring divisibility of $N$ or of $x$ (one choice of integer throughout) costs a factor bounded by
$$
 \frac{2}{r^a}\,\delta_r^{-1},
 \qquad
 \delta_r=\begin{cases}1-3/r&r\in I,\\1-1/r&r\notin I.\end{cases}
$$
This product estimate has just one overall implied constant from the sieve. There are at most two lifts per prime power for the norm and one progression for the affine condition, which uses modulus $4b$ for $p$. Omitting primes of $b$ from the sieve gives the indicated reciprocal survival factors. The prime $q$ divides neither integer. At 2 the norm is odd and the affine progression works directly.

* If there are more than $0.05H$ distinct prime factors outside $I$ through $W$, select any $j$ of them. Their product is at most $W^j\le X^{0.05}$. Summing the product estimate over unordered choices costs at most a constant times
$$
 \frac1{j!}\left(\sum_{r\le W,\ r\notin I}\frac{2}{r-1}\right)^j
 \le \left(\frac{e(4\alpha+o(1))H}{j}\right)^j .
$$
The sum is over primes. The inequality uses Mertens and $\log\log W=H-\log H+\log100$. The last base is below $1/10$ eventually, so this is $O(L^{-0.001})$.
* If the extra copies at unselected primes through $W$ exceed $0.05H$, extract exactly $j$ extras and one base copy for each prime contributing an extra. This gives a divisor $b\le W^{2j}\le X^{0.1}$ whose nonzero exponents $a$ are all at least two, with $\sum_{r^a\Vert b}(a-1)=j$. The product estimate and a geometric weight give an upper bound relative to $U$ of
$$
 \ll (3/2)^{-j}
 \prod_r\left(1+\delta_r^{-1}\sum_{a\ge2}\frac{2(3/2)^{a-1}}{r^a}\right)
 \ll L^{-0.0002}.
$$
For every prime the inner geometric series converges, including at 2, and the product is bounded uniformly because the increments are $O(1/r^2)$ and $\delta_r\ge1/2$ eventually. Here $\log(3/2)/2000>0.0002$.

Summing over roots and lists costs $O(B_X\pi_k)$ per offset as in (C). Outside the discarded events the extra budget is at most $(0.021+0.05+0.05)H$. Combined with $k=\lceil3H\rceil$ for $N$ and the affine cutoff $1.1H$, this proves both multiplicity cutoffs with expected loss $O_{M,\epsilon}(\mu L^{-0.0002})$. The midpoint lower exponent for $R+1$ is $2-3.15(2-2\log2)>0.0668$.

## 4. Removing the two earlier tests

The dual deletion loses $q^{-1+o(1)}$ of candidates by the initial-residue comparison. For first-denominator completions with mixed exponents on primes above $L^6$, a largest occurrence $l$ is at least $X^{1/(2H)}$. Eliminating $l$ leaves powers $\pm1,\pm2$ of the other chosen occurrence $r$. Brun–Titchmarsh gives $O(H/q)$ reciprocal mass per remaining class. The progression for $l$ has length at least $X^{1/(3H)}$ for viable pairs since $\log(D_0q)=o(L/H)$. The sieve in (D) therefore retains a fixed fraction of the unrestricted denominator product. Losses from primes of $ur$ are $H^{O(1)}$ by Mertens. The estimate still applies when $r=l$ by relaxing this equality after the congruence restriction. Summing (D) with $\sum 1/u\ll L$, at most $q$ initial classes and at most $9\cdot 3^{1.3H}$ patterns costs $L^{1.3\log3-2+o(1)}=O(L^{-0.56})$ relative to (C).

With equal large-prime exponents, charge $t\mid x$ once per small part and pattern. The Euler product for $\sum_{t\,\mathrm{smooth}}\tau(t^2)/\varphi(t)$ costs $H^{O(1)}$. If the powers of $p$ differ, at most two residue classes remain modulo $q$. If the powers agree, the positive rational $R_t+4^e$ has numerator of logarithmic size $O(1+H^2)$, restricting the prime $q$ itself. In this last case one must sum over $q$ **after fixing** $t,e,R_t$. The upper weight summed over norm configurations is uniform in $q$, so the loss in either case is $L^{-2+o(1)}$ relative to the expected count. This removal uses no assumptions about the factorization of the cofactor of the selected norm primes.

All deletions together cost $O_{M,\epsilon}(\mu L^{-0.0002})$ in expectation. Markov's inequality at $\mu/4$ and the variance bound in §1 give the asserted exceptional count, with room to spare for $c=10^{-4}$. This improves the error estimate while leaving the arbitrary-prime problem open.

## 5. The short ordered list and the odd packet

The [combined result](../../programs/C.md#combining-the-odd-packet-and-the-arithmetic-count) also passes review. The main conclusion uses $s=\lfloor H^{1/3}\rfloor$ and gives at least $2^s/(100H)$ offsets. I checked two possible sources of bias in this argument. The order of the primes must be preserved when passing to random labels. Also, none of the deletion estimates can afford to drop the rare subproduct condition.

Here is a quantitative variant. For any deterministic integer $s=s(X)$ satisfying
$$
 2^s/H\longrightarrow\infty,\qquad s=o(\sqrt H),
$$
the same result holds with at most $\exp(O(s^2))=L^{o(1)}$ sampled signs per row. For every fixed integer $d\ge1$ the number of exceptional prime inputs is
$$
 \ll_{M,d} \frac X L\left(\frac{H}{2^s}\right)^d .
$$
This error estimate concerns the combined result alone. As there, fix $\alpha=10^{-10}$.

**Model probabilities.** Define $a_q$ by the following independent experiment at each prime $q$. Take a uniform nonzero initial residue, reject the excluded residues, and take a Poisson count of mean $\lambda$ in $[0.8H,1.1H]$, rejecting counts outside the interval. For an accepted count use independent uniform labels in the order of the factors and apply the two target requirements to the first $s$. The first target is nonzero because its residue is 3 modulo 4. The opposite is nonzero by the exclusion of $b=n/2$. If $U,V$ count the hits at these targets, respectively, then
$$
 0\le \mathbf E U-\Pr(U=1,V=0)\le\mathbf E[U(U-1)+UV]\le 2\cdot4^s/n^2 .
$$
Indeed distinct nonempty subsets have independent labels, and one subset cannot contribute to both counts. Thus $a_q\sim 2^s/(2n)$ uniformly, including the cost of the initial residue. The prime number theorem gives $\mu_*:=\sum_q a_q\sim(\log 2)2^s/(8H)$. The exact $a_q$ will be used for centering.

**Joint law.** For $1\le h\le 2d$ distinct primes $q_i$ let $Y_{q_i}$ be the candidate indicators on the actual input primes. I obtain
$$
 \mathbf E\prod_{i\le h}Y_{q_i}=\prod_{i\le h}a_{q_i}+O_{M,d}(L^{-10d}).
$$
In §1 use at most $20dH$ specified entries and adjacent truncation orders at $1000dH$. At each medium prime all rows are disjoint because that prime exceeds $4|q_i-q_j|$. The sum of their local masses is at most $4dH$ after summing over primes. The truncation error is at most $e^{4dH}(4dH)^j/j!$ with $j\ge1000dH$, hence $O(L^{-100d})$. The product of initial moduli costs $O_d(L^{4d})$, and the number of possible assignments per squarefree product is $L^{O_d(1)}$. Bombieri–Vinogradov still pays for all these costs with any fixed log saving. No independence of the actual input indicators is assumed.

For the weighted independent draws divide $I$ into $\lceil L^{20d+10}\rceil$ intervals of equal $\log\log$ length. Modulo $4q_i$ each of the $n_i$ accessible classes has weight $2/(r-1)$ at primes $r$ of that class. Siegel–Walfisz and partial summation give relative errors $O_{d}(L^{-20d-10})$ in the masses of every interval and of each label in it. Indeed the expected mass per interval and label is $\lambda/(n_i\lceil L^{20d+10}\rceil)$, and the absolute errors at the two endpoints can save any fixed power of $L$. The chance of any interval collision among $O_d(H)$ draws is $O_d(H^2L^{-20d-10})$. Otherwise the order is decided by interval membership and the labels are uniform to the required precision. This proves the joint estimate, including the sorting rule. It works as well with an additional affine row and a bounded count there as in §1.

**Moments.** Expand $\mathbf E(\sum_q(Y_q-a_q))^{2d}$ using $Y_q^j=Y_q$ for every $j\ge1$. There are $O_d(L^{4d})$ tuples. The joint estimate changes the result by $O_{M,d}(L^{-6d})$ from the independent Bernoulli model of means $a_q$. In that model a singleton index gives zero. Every other tuple has at most $d$ distinct indices, each contributing an absolute centered moment bounded by $a_q$ since its multiplicity is at least two. Thus the actual moment is $O_{M,d}(\mu_*^d)$ and the chance of fewer than $\mu_*/2$ candidates is $O_{M,d}(\mu_*^{-d})$.

**Deletions.** At fixed admissible initial residue the sum over successful sets and roots of $e^{-\lambda}/D_0$ is $O(2^s/n)$ by the same ordered-draw calculation, enlarging each $1/r$ to $1/(r-1)$. Imposing that residue costs $O(1/q)$ in the upper sieve. Thus (E) is valid uniformly, including for a residue chosen by a competing completion. The affine overflow estimate of §1 follows by subtracting the joint mass through $1.1H$ from the candidate mass. Its relative loss is $O(L^{-0.004})$, since the additive joint errors are negligible even for probabilities of order $1/n$.

The bounds of §3 now apply to (E) unchanged. The fixed modulus $q$ is coprime to every viable additional factor. The medium count plus the extra budget is at most $1.221H$ for either integer. In the mixed case (D) already contains the prescribed residue cost, and summing the other variables costs $O(L^{-0.56})$ relative to that same weight. In the equal-exponent case (E) applies separately at each allowed residue and each allowed $q$. Restricting to two residues gives a saving $O(1/q)$, while restricting to $O(1+H^2)$ primes gives $O(H^3/L^2)$ after summation since $n\asymp L^2$ throughout. The smooth-part Euler product only costs $H^{O(1)}$. Hence the expected loss is $O_M(\mu_* L^{-0.0002})$. The probability of losing $\mu_*/4$ candidates is $O_M(L^{-0.0002})=o(\mu_*^{-d})$ for each fixed $d$. Finally $\mu_*/4>2^s/(100H)$ eventually.

Complementation using the last block gives counts $2,0$ at the two centered labels. The [packet argument](NormPackets.md) uses $k=s+1$ and its sign bound has logarithm $O(s^2)$. The lower bound for the individual-tail method follows from $2-1.3\log2>1.098$, uniformly over disjoint groupings. This comparison counts sampled signs only. The supply proof exploits a hit in a short list and does not require that Fourier analysis be the fastest way of finding it.
