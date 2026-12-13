# A global quadratic character and the exact divisors of $p-1$ can miss every polynomial family

**Paper theorem.** For a set of ordinary primes $p\equiv1\bmod840$ of positive lower relative density among primes there exist $z\in\widehat{\mathbb Z}$ and profinite units $u,v$ with
$$
z=p u^2,\qquad z-1=(p-1)v^2,\qquad z_p=p
$$
such that $z$ misses **every primitive polynomially solvable residue class** of the Erdős–Straus equation. One may require the ordinary primes $p$ themselves to be solvable.

Thus every odd Jacobi symbol of $z$ agrees with that of $p$, including zeros. The nonresidue primes of $z$ come from the single global quadratic character modulo $p$, with divergent reciprocal sum. The divisibilities $d\mid z-1$ agree with $d\mid p-1$ for **every** positive integer $d$, even with the square class of each quotient retained. This closes two loopholes in the [sparse construction](LocalProduct.md). There, $z=1\bmod q$ at almost all places in the sense of prime density, and the negative primes are sparse.

The conclusion concerns implications that hold for arbitrary compatible systems of residues. In particular, if one substitutes $z$ for the input in [Exchange](Exchange.md), neither congruence can hold, even allowing all finite offsets. A direct hit $s\mid u+zn$, $s=4Dun-1$ is label II2 in the table cited below. In the auxiliary case put $w=(z-1)/(4nD)$ in the profinite ring. A mark with $4nD\mid z-1$, $s=4nDu-1$, $s\mid u+nLA$, $A\mid L$, $L\mid w+u$ gives $s\mid 1+4(nA)^2D(L/A)$ and $4nDL\mid z+s$, hence I1. Here $u$ in the mark denotes an ordinary positive integer. The theorem leaves open proofs using the actual magnitude or factorization of $p+s$, or the requirement that the input is an ordinary integer. Indeed the only positive integer of the form $pu^2$ with $u$ a profinite unit is $p$.

The finite [Lean steps](../ESC/GlobalMark.lean) check the pair estimate and the second-moment selection rule. The three public theorems report only `propext`, `Classical.choice` and `Quot.sound`. The analytic and profinite arguments below are outside Lean.

## A regularity condition attained by ordinary primes

Let $Y$ be sufficiently large but fixed. Use one reduced progression of primes with the following properties.

* $p-1=840H$ and $H$ has no prime divisor $\le Y$. Prescribe the exact valuations at $2,3,5,7$ and take $p=4\bmod\ell$ for $7<\ell\le Y$. Then $p$ is a unit square at every prime through $Y$.
* Optionally fix $p=-1\bmod b$ for a fresh prime $b>Y$, $b\equiv3\bmod4$. This guarantees solvability via [the dual label](PointwiseMoment.md) at $i=(b+1)/4$ with divisor $i$.

With an absolute constant $A$, independent of $Y$, a positive lower proportion in this progression satisfies
$$
D_H(T)=\#\{t\mid H:t\le T\}\le A\log^3(2T)\qquad(T\ge1). \tag{1}
$$
Indeed for primes in $(X,2X]$ every $t\mid H$ is coprime to the progression modulus $B$, also to $b$ if used. For $t\le\sqrt X$ the extra condition $p=1\bmod t$ costs $O(1/\varphi(t))$ in relative proportion by [Brun–Titchmarsh](https://doi.org/10.1112/S0025579300004708) modulo $Bt$ and the prime number theorem in the fixed progression. The constant is absolute once $X$ is sufficiently large in terms of $B$. The mean of $D_H(T)$ is $O(\log(2T))$ up to $\sqrt X$, by the Euler product for $\sum_{t\le T}1/\varphi(t)$. Markov's inequality on dyadic $T$ and at $\sqrt X$ costs $O(1/A)$ in total. Enlarge $A$ by an absolute factor for interpolation and use $\tau(H)\le2D_H(\sqrt X)$ to cover larger $T$. Fix this $A$ before choosing $Y$.

## Counting labels after fixing the divisibility data

Use the seven families of [Elsholtz–Tao, Proposition 1.9](https://arxiv.org/html/1107.1010v6#S10) as in [Kastoris, Table 1](https://doi.org/10.5281/zenodo.24733277), splitting roots into individual residue classes. Write $N_m$ for their number with modulus $m$, allowing repetitions. Retain a label only if its residue equals 1 modulo $t=\gcd(m,H)$ and, if $4\mid m$, also modulo 4. Put $r=m/t$ and write $B_r$ for the number of retained labels with this $r$. This uses the full exponent of $H$ where available and does not require $t,r$ coprime.

By [Pasky's compressed-modulus lemma](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md#L17-L38), [checked here](reviews/SparsePlaces.md#extensions-and-attribution), each retained label has $m\ll r^C$ for an absolute $C$. In that lemma keep the principal 4 with $t$ and use compression $r/4$ for the even moduli, $r$ otherwise. For each fixed positive integer $k$ we have uniformly in $H$ satisfying (1)
$$
\sum_{r\le R} B_r^k \ \ll_{k,A}\ R\log^{O_k(1)}(2R). \tag{2}
$$

Here are details of uniformity. In $B_r\le\sum_{t\mid H,\ t\ll R^C} N_{tr}$ both the number of $t$ and each $\tau(t)$ cost only powers of $\log(2R)$ by (1). We bound the $k$th moment of $N_{tr}$ for each such fixed $t$.

* I2, I3 and II3 cost at most a fixed power of $\tau(tr)$ by the modulus factorizations, since the odd unit root block of I3 has at most two choices per prime power. II2 costs at most $\tau(tr+1)^2$. Ordinary divisor moments handle the first bound, and the polynomial argument below handles the second.
* For I1 sum $\tau(4a^2d+1)$ over $ad=tr/4$. For I4 and II1 sum $\tau(a+b)$ over $ab=tr/4$. Taking the $k$th power costs an additional factor $\tau(tr)^{k-1}$ by Hölder. Split $t=t_1t_2$ between the two factors, so $a=t_1x$ and $d$ or $b=t_2y$ with $4xy=r$. Such a split is possible since $t$ is odd. Cauchy removes the divisor weight in $x,y$ using ordinary divisor moments. In a dyadic box fix the variable on the shorter side, and write $V$ for the upper endpoint of the longer side. The polynomials in the remaining variable are $4t_1^2t_2x^2y+1$ and $t_1x+t_2y$. In the second, remove the content, a divisor of the coefficient of the varying variable, costing at most $\tau(t)$. The primitive linear polynomial has at most one root modulo any prime power. The first polynomial has no roots at bad coefficient primes or at 2 and at most two simple roots elsewhere.
* Discard $r\le\sqrt R$ first at cost $O(R^{1/2+o(1)})$ by the pointwise divisor bound and $tr\ll R^{C+1}$. Thus $V\gg R^{1/4}$ and all polynomial values have size at most $V^{C'}$ with absolute $C'$ for large $R$. For any fixed moment $h$, the sum of $\tau(P(n))^h$ up to $V$ is $O_h(V\log^{O_h(1)}(2V))$. As in [the earlier mass estimate](PointwiseMoment.md#mass-estimates), remove the bounded number of prime occurrences larger than $V$ and greedily group the rest into products $\le V$. Consecutive groups have product above $V$, so their number is bounded. Thus $\tau(P(n))^h\ll\sum_{d\mid P(n),\,d\le V}\tau(d)^{O_h(1)}$. Count at most $2^{\omega(d)}(1+V/d)$ roots in the interval and use Euler products. This also applies to $tr+1$ in the variable $r$. Summing the box estimates proves (2).

Consequently for any fixed $c\ge1$, $Q\ge 3$, with $P^+(r)$ denoting the largest prime factor and $P^+(1)=1$,
$$
\sum_{P^+(r)\le 2Q} \frac{B_r^2 c^{\omega(r)}\tau(r)}{r}
\ll_{A,c} (\log(2Q))^{O_c(1)}. \tag{3}
$$
In each dyadic range $(R,2R]$ apply Cauchy with measure $1/r$. The unrestricted fourth moment with squared divisor weights is polylogarithmic in $2R$ by (2), Cauchy and ordinary divisor moments. The smooth harmonic mass is at most $R^{-\sigma}\prod_{\ell\le 2Q}(1-\ell^{-1+\sigma})^{-1}$ over primes, $\sigma=1/\log(2Q)$. This product is polylogarithmic in $2Q$ by Mertens' bound. Summing the resulting exponential decay in $\log R/\log(2Q)$ proves (3).

## Assigning the coordinates

Initially construct a **unit** profile $x$, allowing a temporary free unit at $p$. At each other prime $\ell$ use normalized Haar on the choices with $x_\ell/p$ and $(x_\ell-1)/(p-1)$ both unit squares. For any prescribed residue modulo $\ell^a$ this local probability is
$$
\le C_0 \ell^{-\max(0,a-v_\ell(H))}
$$
for an absolute $C_0$. At $\ell=2,3,5,7$ this follows from the fixed valuations of 840 and the unit-square criteria. At an odd $\ell\mid H$ take $x_\ell=1+(p-1)v$ with $v$ a unit square. Otherwise for $\ell>7$, $\ell\ne p$, the two conditions admit $\ell/4+O(1)$ nonzero classes distinct from 1. Expand their two quadratic-character indicators using $\sum_a\chi(a(a-1))=-1$, obtained by counting $(2a-1)^2-(2b)^2=1$. At least one class always exists, namely $p\bmod\ell$. All lifts are allowed.

Work first with any finite list of labels. Assign primes in increasing order. Through $Y$ take the local laws unchanged. No retained label whose reduced modulus $r$ has only these primes can hit. Indeed its full residue would be a unit square at every prime of $m$, since all other primes in $m$ divide $H$ to at least the required depth. This contradicts the square obstruction. It also excludes $r=1$.

At a prime $q>Y$ process labels with $P^+(r)=q$. Let $F_q$ be the sum of their individual local probabilities at $q$ for labels still compatible with all earlier choices. If $F_q\le1/2$, sample the local law conditioned on avoiding the union of those labels. Otherwise flag a failure and sample the original law. In both cases, given **any** prior history, conditional probabilities of individual residues cost at most twice the initial bound.

For $r=q^ia$, $s=q^jb$, $i,j\ge1$, $P^+(ab)<q$, the probability of simultaneous previous compatibility for a pair of labels is bounded by $c^{\omega(ab)}/\operatorname{lcm}(a,b)$ for fixed $c=2C_0$. Incompatible residues cost zero. When both ask for powers of one prime, retaining the larger reduced exponent suffices, since the same $v_\ell(H)$ is subtracted from both. Thus
$$
\mathbb E F_q^2\le C_0^2\sum_{r,s} B_r B_s
 \frac{c^{\omega(a)} c^{\omega(b)}}{q^{i+j}\operatorname{lcm}(a,b)} .
$$
Apply [stage and pair_bound](../ESC/GlobalMark.lean) to the finite set of reduced moduli in the list and the symmetric kernel, replacing $B_r B_s$ by $B_r^2$ after summation. For fixed $a$,
$$
\sum_{P^+(b)<q}\frac{c^{\omega(b)}}{\operatorname{lcm}(a,b)}
\le \frac{c^{\omega(a)}\tau(a)}a
\prod_{\ell<q}\left(1+\frac c{\ell-1}\right).
$$
Indeed split $b=d h$ by $d=\gcd(a,b)$, sum over $d\mid a$, and drop the restriction on $h$ beyond smoothness. Summing $q^{-j}$ now saves $O(1/q)$. For primes in $[Q,2Q)$ equation (3) yields
$$
\sum_{Q\le q<2Q}\mathbb E F_q^2
\ll \frac{(\log(2Q))^{O(1)}}{Q}
$$
since each $r$ occurs at a unique largest prime. In detail the row sum of the kernel is at most $(\log(2q))^{O_c(1)} c^{2\omega(a)}\tau(a)/(qr)$, so (3) applies with $c^2$. This is summable over dyadic blocks. Choose $Y$ large enough that the tail is less than $1/4$, independently of the progression and $H$. By [survives](../ESC/GlobalMark.lean) there is a history with no failure. All probabilities for finite lists can be computed on finite residue spaces.

Compactness gives one unit profile avoiding all seven families. It misses every primitive polynomial class by [Kastoris, Lemma 2.1](https://doi.org/10.5281/zenodo.24733277). Now replace its coordinate at $p$ by $p$ itself. A primitive class with modulus divisible by $p$ is impossible there and membership in every other class is unchanged. The resulting $z$ has the stated two unit-square relations.

## Scope and sources

The choice of the largest prime and the conditional distortion follow the strategy of [Balister, Bollobás, Morris, Sahasrabudhe and Tiba](https://arxiv.org/abs/1811.03547), also discussed in [Pasky's covering memo](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/covering_distortion_dual.md). The specific point here is to remove the actual known prime powers in $p-1$ **before** ordering labels and then estimate the resulting multiplicities. [Pasky's sign-word model](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_STANDARD_PRIME_SIGNS.md) treats signs at selected standard primes in a different setting.

The December 12 Chicago refresh included arXiv, OpenAlex, [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [Adeel's Lean update](https://github.com/Adeel-19U/erdos-straus-lean/commit/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Wang's AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) and [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). No external formalization was imported.
