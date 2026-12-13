# Independent review of the product of local sets

I checked [LocalProduct](../LocalProduct.md) at SHA-256 prefix `d5c4ba52ab19` and [SparsePlaces](SparsePlaces.md). I found no gap in these paper arguments. The statements are about independent choices in the unit coordinates. An ordinary prime fails to be a unit at its own place, and no single ordinary prime avoiding all solution labels is produced.

## Attribution and compression

I checked the seven congruences against [Elsholtz–Tao, Proposition 1.9](https://arxiv.org/html/1107.1010v6#S1.SS9), and the count against Pasky's [compressed-modulus argument](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md#L17-L50) and [sparse-prime audit](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_UNIVERSAL_NR_AUDIT.md#L34-L66). Pasky already gives the parameter count, polynomial control on the full modulus and a way to select surviving profiles with infinitely many varying coordinates. [Kastoris](https://doi.org/10.5281/zenodo.24733277) gives a stronger measure estimate on a single slice and exact reconstruction on bounded levels of several slices. Pasky's [label Cantor example](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/z11_label_cantor.md) concerns an exponent map, and [the ladder dimension note](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/z36_hj_cantor_dimension.md) concerns continued fractions. The extra assertion here is that **every selection from a single Cartesian product** survives, with prescribed positive dimension at each place. I found no such statement in those sources. No priority claim is needed.

I checked the [SparsePlaces](SparsePlaces.md) argument at SHA-256 prefix `e96b73b74e21`. In the dual parameterization with $i=abd$, multiplication by $b$ sends $z+4a^2d$ to $bz+a$ modulo $4abd-1$. The active primes cannot divide $a+b$, since $b$ is invertible and $z$ reduces to a nonsquare there. The exact gcd assertion therefore holds, and the second tuple bound of [the earlier review](Switch.md) uses only positivity of its parameter. In the inverse count, $st\equiv1\pmod{4ad}$ gives $s,t\equiv-1$ on the retained block, yielding the first tuple bound with parameter $RA\le R^2$. Both apply to whole active prime powers. In the other families the construction reduces to the four weighted variables in the note. After ordering the three summands, the product $e^2(zd)(xz)(xd)$ costs $O(R^4)$ with five powers, giving the claimed $4/5$ exponent. Each of the three displayed bilinear factorizations has a positive target. Odd-prime unit roots lift uniquely once the sign of the root is chosen. These checks also explain why the seven-family count works for partly retained prime powers, where the exact gcd assertion for whole active primes would be inappropriate.

A primitive polynomially solvable cylinder satisfies the claimed extension via the finite family cover of its large prime representatives. A unit profile contradicting that cover gives a reduced class at the combined modulus, hence arbitrarily large contradicting primes by Dirichlet. Simultaneous resets and the prescribed finite transcript argument are valid. One must fix the additional residues to match a surviving profile. Arbitrary independent residues at a fixed nonsquare prime need not survive.

## Checks on the product construction

For a digit set $C_{q,\delta}$ with $\lfloor\delta j\rfloor$ free digits through level $j$, the number of prefixes is $q^{\lfloor\delta j\rfloor}$. Uniform independent free digits give ball mass at most $q(q^{-j})^\delta$. This proves the lower dimension bound by the mass distribution principle, while the prefix covers prove the upper bound. The infinitely many free digits guarantee perfection. The affine and multiplicative embeddings used here scale distances by fixed nonzero constants.

At a sparse prime sample $B_q=\lfloor q^\delta\rfloor$ distinct nonsquare reductions without replacement and lift each uniformly to a center $\alpha$. For a specified target modulo $q^e$ the chance that any $\alpha(1+q C_{q,\delta})$ meets it is bounded by
$$
\frac{2B_q q^{\lfloor\delta(e-1)\rfloor}}{\varphi(q^e)}
\le 3q^{-(1-\delta)e}.
$$
Independence is needed across primes only. For an additive translate $1+q^K(Y+C_{q,\delta})$ with $Y$ Haar on $\mathbb Z_q$, the cost at $e>K$ is at most $q^{-(1-\delta)(e-K)}$. At $e\le K$ it agrees with 1. Thus the compressed modulus $N$ peels precisely the paid depths, and any possible class is 1 modulo $m/N$. At 2 retaining at least three digits respects 840 and preserves the initial 4 in the relevant families.

For each $N$ the primes at which positive depth was peeled are already specified by $N$. There is no factor counting choices at all other primes dividing $m$, because they have the identical projected value 1. The $3^{\omega(N)}$ loss is $N^{o(1)}$. At a finite stage only finitely many extra clusters induce further choices. A new hit through a deeper cluster requires $q^{K+1}\mid m$, since otherwise its coordinate could be replaced by 1. Polynomial control of $m$ forces $N$ into the convergent tail. All probabilities are unconditional on a common space of random centers. In particular the argument needs no independence after conditioning on previous survival. A final hit would already occur after finitely many additions, since a family residue reads finitely many coordinates. Compactness and perfection at 1 follow by letting the starting depths tend to infinity at each prime.

## Hausdorff dimension exactly one fifth

Retain the original $\delta_0<1/5$, sparse set $S$ and a convergence exponent $0<\beta<1/5-\delta_0$ with $\sum_{q\in S}q^{-\beta}$ sufficiently small for the initial step. The same hypotheses permit **Hausdorff dimension $1/5$ at every prime**, including within each of the $\lfloor q^{\delta_0}\rfloor$ chosen nonsquare residue classes at $q\in S$. The number of distinct reductions here still uses $\delta_0$.

Begin with 1 everywhere and the initial sparse clusters of dimension $\delta_0$. Fix $\delta_n\uparrow1/5$ strictly below $1/5$. Index the initial nonsquare centers by their order of uniform sampling without replacement, so each index has a uniform marginal. Enumerate the countably many centers consisting of 1 at every place and each indexed nonsquare center $\alpha$ at its own place. Visit each infinitely often. At step $n$ choose a sufficiently large deterministic $K_n$, with $K_n\ge n+3$, and add a cluster of dimension $\delta_n$ at the selected center. At 1 use the same deep additive construction as before. At $\alpha$ add
$$
\alpha(1+q^{K_n}C_{q,\delta_n}).
$$
The original cluster contains $\alpha$ since all digits may be zero. A new hit requires $e=v_q(m)>K_n$. Here the paid depth is the **whole** $e$, since $\alpha$ is a random unit in a nonsquare residue class. For each indexed center the unconditional hit cost at this coordinate is at most
$$
\frac{2q^{\lfloor\delta_n(e-K_n)\rfloor}}{\varphi(q^e)}
\le 3q^{-(1-\delta_n)e}.
$$
One uses a single cluster at this place in any particular hit. Dependence between clusters sharing the same center is harmless.

To check summability let $T_n$ be the finite set of primes visited through step $n$. After counting the classes and absorbing subpower losses, the union bound for each $N$ supported on $S\cup T_n$ costs at most
$$
C_n\prod_{q\in S\setminus T_n} q^{-\beta v_q(N)}
\prod_{q\in T_n}q^{-\gamma_n v_q(N)}
$$
for some $\gamma_n>0$. Indeed take the total exponent loss below both $1/5-\delta_0-\beta$ and $1/5-\delta_n$. The finite factor $C_n$ is independent of $K_n$. This mixed Euler product converges because only finitely many primes have the weaker exponent $\gamma_n$. As $K_n$ increases the polynomial bound forces any new hit into an arbitrarily small tail. Choose each tail cost below a summable budget leaving positive survival probability.

At a fixed prime there are finitely many centers. All limit points of clusters with indices tending to infinity at that prime lie among these included centers. Each local set is therefore compact and perfect. Countable stability of Hausdorff dimension and infinitely many visits at each center give exactly $1/5$ locally and on each selected nonsquare fiber. This argument establishes neither positive measure in that dimension nor an upper bound on possible dimensions.
