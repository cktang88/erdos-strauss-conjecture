# A Cartesian product missing all seven polynomial families

**Paper theorem.** Residues at different primes can vary independently, with a perfect set of choices at **every** prime, while avoiding every polynomial class of [Elsholtz and Tao, Proposition 1.9](https://arxiv.org/html/1107.1010v6#S10). This is a result about compatible systems of residues. It provides no ordinary counterexample.

The input is [Pasky's compressed-modulus lemma](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md#L17-L38) and the method of [releasing coordinates](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_UNIVERSAL_NR_AUDIT.md#L34-L64). The [first review](reviews/SparsePlaces.md) checks the count and the case of one chosen nonsquare per prime with independent resets. The extra step here is to retain a whole product of sets of positive dimension. We use no model-theoretic assertion from those notes. The finite arithmetic behind the two prime tests is in [Origins](Origins.md) and [Exchange](Exchange.md). The dimension argument is outside Lean. The [independent review](reviews/LocalProduct.md) obtains dimension exactly $1/5$ by allowing the dimensions of additional sets to tend to that value. This gives no claim of optimality.

## Statement

Fix $0<\delta<1/5$ and $0<\beta<1/5-\delta$. Let $S$ be any set of primes above 7 with $\sum_{q\in S} q^{-\beta}$ sufficiently small in terms of these two parameters. For instance one may use an infinite subsequence of rapidly increasing primes. There are compact perfect sets $E_q\subset\mathbb Z_q^\times$ with the following properties.

* Each contains 1 and has Hausdorff dimension $\delta$ in the usual $q$-adic metric. Every point of $\prod_q E_q$ equals 1 modulo 840.
* For every $q\in S$ at least $\lfloor q^\delta\rfloor$ different nonsquare residue classes modulo $q$ meet $E_q$ in sets of dimension $\delta$.
* The **entire product** misses every class in the seven families. In particular, any subset of $S$ can be switched to nonsquare reductions, all remaining coordinates kept at 1, with joint avoidance for all choices inside those fibers.

## What the counting lemma supplies

A label is a class $r\bmod m$ in the seven families, taking the joint modulus for double congruences and splitting root conditions into classes. If $N\mid m$ and $r\equiv1\bmod m/N$, count the label at $N$. For moduli with a principal factor 4, retain that 4 in $m/N$ on the principal block. The two parts need not be coprime. At $N=1$ the count vanishes. At fixed $N>1$ the number including all possible $m$ is $O_\epsilon(N^{4/5+\epsilon})$, and $m\le C N^C$ for an absolute $C$. The [checked derivation on paper](reviews/SparsePlaces.md#extensions-and-attribution) uses the weighted equation $4xyzd=Lx+My+Hz$ with each pair of coefficient slots having product at most $N^2$. All recovered parameters and moduli have polynomial size. This uniformity is essential when adding a deep coordinate.

## Independent choices

Let $C_q$ consist of $q$-adic integers whose digit at position $j$ (counting from 1 for the units) is free if $\lfloor\delta j\rfloor>\lfloor\delta(j-1)\rfloor$ and 0 otherwise. There are $q^{\lfloor\delta j\rfloor}$ allowed prefixes of length $j$. Covering by these balls gives dimension at most $\delta$. Giving the free digits independent uniform law gives every such ball mass at most $q(q^{-j})^\delta$. The mass distribution principle gives the reverse inequality. This is a compact set without isolated points.

Start with 1 at each place. For $q\in S$ choose $\lfloor q^\delta\rfloor$ distinct nonsquare residues uniformly without replacement and lift them to units $\alpha$ by normalized Haar law in their classes. Add the whole sets
$$\alpha(1+q C_q)$$
to the options at $q$. The experiments for distinct primes are independent. For a prescribed residue modulo $q^j$, $j\ge1$, the probability that **some** added set meets it is at most
$$
\frac{2\lfloor q^\delta\rfloor q^{\lfloor\delta(j-1)\rfloor}}{\varphi(q^j)}
\ \le\ 3q^{-(1-\delta)j}.
$$
Indeed each allowed digit prefix fixes one residue for the multiplier. No independence within a place is needed.

If a label hits some point of this product, let $N$ be the product of the full prime powers in $m$ where an added option was used. Elsewhere the residue is 1. For fixed $N$ and fixed label the probability is bounded by $3^{\omega(N)}N^{-1+\delta}$. This argument already includes every choice of which primes to keep at 1. Each label depends on finitely many coordinates, and only a countable union over $N$ and labels is used. Choose $\epsilon>0$ small and absorb $3^{\omega(N)}=N^{o(1)}$ in the slack. The counting lemma bounds the probability of **any** hit by
$$
C_{\beta,\delta}\sum_{\substack{N>1\\q\mid N\Rightarrow q\in S\ \text{for prime }q}} N^{-\beta}
=C_{\beta,\delta}\left(\prod_{q\in S}(1-q^{-\beta})^{-1}-1\right).
$$
For the stipulated small sum this is less than $1/4$.

## Perfect sets also near 1

Visit each prime infinitely often. At step $i$ of the overall sequence, at prime $q$, add a cluster
$$
1+q^K(\gamma+C_q),
$$
where $\gamma$ is an independent Haar integer in $\mathbb Z_q$ and the depth $K$ will be chosen deterministically, increasing at this prime and at least 3. At exponent $k\le K$ the cluster is indistinguishable from 1. At $k>K$ a specified residue is attained with probability at most $q^{-(1-\delta)(k-K)}$, by the same digit count.

For a hit involving the new cluster which was impossible before its addition, necessarily $q^k\mid m$ with $k>K$. Otherwise substituting 1 gives the old hit. For each prime of $m$, use the depth of its selected cluster, depth zero for an original nonsquare option, and no active part for 1. Include $q^{\max(0,k-K)}$ in $N$ for that selection at a prime of exponent $k$. Once again $r\equiv1\bmod m/N$. The factor 4 is retained since $2\notin S$ and deep options have depth at least 3.

At step $i$ only finitely many deep clusters have been added. For a fixed $N$ and label, union over choices of these clusters or the original options at their primes costs a factor depending on $i$ but independent of the new depth. At other primes $N$ specifies the active blocks. For each choice the projections to distinct primes are independent, with the same probability bound as above. We always bound **unconditional** probabilities. The new hit has $m\ge q^{K+1}$, hence $N\ge(q^{K+1}/C)^{1/C}$. The sum of $N^{-\beta}$ over numbers supported on $S$ enlarged by the finitely many visited primes is finite. Its tail goes to zero. Choose $K$ so that this new loss is less than $2^{-i-2}$, numbering from 1.

There is positive probability of no hit at any stage. Every hit at the limit would concern a finite modulus and finitely many chosen clusters, so would already occur at a finite stage. Each coordinate set is compact since the added clusters converge to 1. It is perfect since each cluster is perfect and 1 is an accumulation point. Countable stability and invariance under translations and nonzero scalings give the stated dimension.

## Consequence for ordinary primes

Choose finitely many primes from $S$ as the first prime nonresidues and choose any of the indicated nonsquare options there. Set the other coordinates to 1. Any **finite** list of polynomial labels can be defeated by arbitrarily large ordinary primes with these initial signs. Match the chosen point at the combined modulus and at every prime up to the last specified one, including the condition modulo 840. Use CRT, Dirichlet and reciprocity. Such primes can even be required to be solvable by also prescribing $p\equiv-1$ at a fresh prime 3 modulo 4. See the [finite transcript argument](reviews/SparsePlaces.md#what-this-rules-out).

The order of the quantifiers matters. The ordinary primes can change with the list. A prime $p$ is not a unit at its own place, and for each $p>1$ the integer $p-1$ has only finitely many prime divisors. By contrast every profile in this construction equals 1 modulo each prime outside $S$. A proof exploiting the factorization of the actual $p-1$ or the relation between its magnitude and the auxiliary inputs avoids that inference.
