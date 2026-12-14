# When the second copy of a prime matters

Choose a first denominator $K=(p+t)/4$. How much of the factorization of $K$ do we need? On a whole interval of scales, searching all divisors of $K$ typically fails both tests. Allowing each prime one extra copy typically reaches **every** possible target.

## Statement

Fix $\log 2<\theta<\log 3$ with natural logarithms. For each sufficiently large $X$, choose **one** prime
$$
t\equiv3\bmod4,\qquad (\log X)^\theta\le t\le 2(\log X)^\theta
$$
before choosing $p$. Such primes exist by the prime number theorem in progressions. Consider the primes $t<p\le X$, $p\equiv1\bmod4$ for which every prime $r\mid p+14$ has $(-14/r)=1$ (Legendre symbol). Put $B=X/(\log X)^{3/2}$.

**Proposition (paper proof).** With $o(B)$ exceptions, both of the following hold at this same $t$.

1. No divisor of $K$ is $-1$ or $-1/4$ modulo $t$. Equivalently the two targets $-K,-1/4$ are both missed, since complementation exchanges $-1$ and $-K$.
2. Even the divisors of $\operatorname{rad}(K)^2$ reach every nonzero residue modulo $t$. Here the radical is the product of distinct prime factors.

The error is uniform in the prescribed prime $t$. The exceptional inputs may depend on $t$. [The lower bound](QuadraticMenus.md#many-represented-primes-for-any-fixed-l) gives $\gg B$ inputs even in each of the classes 289 and 529 modulo 840 with $v_3(p+14)=3$. In particular, on almost all inputs in those subclasses the fixed test using $p+14$ modulo 56 fails and the moving test succeeds. Omitting the splitting condition and the corresponding sieve exclusions gives the same proposition for all primes $p\equiv1\bmod4$ with $B=X/\log X$.

**Why this gives denominators.** The [exact completion test](../ESC/Completion.lean) at $K$ asks for $d\mid K^2$ in either target class. For $4d\equiv-1\bmod t$, put
$$
y=\frac{pK+p^2d}{t},\qquad z=\frac{pK+K^2/d}{t}.
$$
Both are integers since $p\equiv4K\bmod t$ and $t\nmid K$. Multiplying $(ty-pK)(tz-pK)=p^2K^2$ gives $4/p=1/K+1/y+1/z$. A divisor $d\equiv-K$ gives the other branch with $y=p(K+d)/t$, $z=p(K+K^2/d)/t$.

For example, $p=217849$, $p+14=27\cdot8069$, $t=19$ and $K=54467=7\cdot31\cdot251$. Its eight divisors give residues $1,4,7,8,9,10,12,13$, missing 14 and 18. Its square reaches all 18 units. Taking $d=7\cdot31\cdot251^2$ gives
$$
\frac4{217849}=\frac1{54467}+\frac1{34147956949925700}+\frac1{624504300}.
$$
[Integer check](../scripts/ternary.py).

## Count collisions before choosing the target

Let $G=(\mathbb Z/t)^\times$ with $N=t-1$. First take $n$ independent uniform elements $x_i$ of $G$. A word $w\in\{0,1,2\}^n$ gives the product $\prod x_i^{w_i}$. There are $M=3^n$ words. Write $C$ for the number of ordered pairs giving equal products and $m$ for the number of missing elements.

By Cauchy–Schwarz on the nonempty fibers, $M^2\le(N-m)C$, whence $M^2(N+m)\le N^2 C$. To average $C$, keep the **same** $x_i$ in the two words. If two exponents differ by one at any coordinate, fixing all other labels leaves exactly one value giving equality. If the words differ but every difference is even, at most two values work, by the quadratic equation at a differing coordinate. There are only five same-parity pairs per coordinate out of nine. Allowing the $M$ diagonal pairs separately gives
$$
N\,\mathbf E C\le 9^n+5^n+N3^n,\qquad
\mathbf E(m/N)\le(5/9)^n+N/3^n .
$$

Choose $a,\delta>0$ small and $\rho$ such that
$$
\theta/\log3<\rho<1-2a,\qquad (1+\delta)\log2+2a<\theta .
$$
Write $H=\log\log X$. Given $k\ge\rho H$ uniform labels, keep $J$ aside and apply the calculation with $n=k-J$. Take $0<c<\min(\rho\log3-\theta,\rho\log(9/5))$ and then fix $J>2\theta/c$. For large $X$ the expectation is at most $e^{-cH}$. Except with probability at most $e^{-cH/2}$, the missing fraction is at most $e^{-cH/2}$. Translate the attained set by each of the $J$ unused labels individually. Conditional on the first $n$, the probability that some class escapes all translates is at most $N(m/N)^J$. On the good event this is $o(1)$. Each translation is itself an allowed product. Hence failure of full coverage has probability $o(1)$, uniformly in $k\ge\rho H$.

[Lean](../ESC/Ternary.lean) proves the collision bound, the deficit inequality, the average in integer form, the quadratic root count and the conversion from coverage to a solution. The translation argument and the following number theory are on paper.

## From uniform labels to divisors of an integer

We need only an upper bound for the exceptional sets. No independence hypothesis about factors of $p+t$ is needed.

**Sieve estimate.** In an interval of length $Y$ forbid $\nu_\ell\le3$ residue classes at each prime $5\le\ell\le Y^{1/20}$. The surviving count is
$$
\ll Y\prod_\ell(1-\nu_\ell/\ell).
$$
Indeed, the [arithmetic large sieve, Theorem 25.16](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf) with limit $\sqrt Y$ has denominator at least the sum over squarefree $m\le\sqrt Y$ supported on these primes of $\prod_{\ell\mid m}\nu_\ell/(\ell-\nu_\ell)$. The unrestricted sum is the reciprocal of the displayed product. Under its normalized weights, $\mathbf E\log m=\sum\nu_\ell\log\ell/\ell\le(3/20)\log Y+O(1)$ by Mertens. At least half the mass remains below $\sqrt Y$ by Markov's inequality.

Discard $p\le X^{1/10}$ throughout. For $p$ affine in the interval variable, at primes away from the leading coefficient and 14 forbid $p=0$ and also $p=-14$ if $(-14/\ell)=-1$. The latter primes occupy half the reduced classes modulo 56. [Mertens in fixed progressions](https://arxiv.org/abs/1309.7482) gives a product $\ll(\log Y)^{-3/2}$ before omissions. For $Y$ between fixed positive powers of $X$ and $X$, omitting primes dividing a nonzero integer of size $X^{O(1)}$ costs at most $H^{O(1)}$. Split at $\log X$ and use Mertens below it and the number of prime factors above it.

**Record the exact set.** Take the primes in
$$
I=[\exp((\log X)^a),\exp((\log X)^{1-a})],\qquad
\lambda=\sum_{q\in I}1/q=(1-2a)H+o(1).
$$
Write $S$ for those dividing $K$. For a specified $S$ of size $k\le4H$, put $D=\prod_{q\in S}q=X^{o(1)}$. Write $p=Dj-t$. The sieve applies with $Y\asymp X/D$. Omitting the primes dividing $D$ costs $1+o(1)$ since $k/\min I=o(1)$. At each $q\in I$ outside $S$ forbid also $p=-t$, distinct from $0,-14$ since $q>t>14$. All such primes lie below the sieve limit. Thus
$$
\#\{p\text{ with this exact }S\}\ll B\,e^{-\lambda}/D .
$$
For $k_0=\lfloor4H\rfloor$ or more factors, choose any $k_0$ of them and drop the additional exclusions. Summing gives $\ll B\lambda^{k_0}/k_0!=o(B)$. For smaller $k$, the exact-set estimate sums to $\ll B e^{-\lambda}\lambda^k/k!$. By the Poisson tails, outside $o(B)$ inputs we have $\rho H\le k\le(1+\delta)H$.

**Transfer the collision calculation.** For a symmetric failure event in the residues of the $k$ primes, sum the exact-set bound over ordered tuples and divide by $k!$. Allowing repetitions only increases this nonnegative sum. The resulting upper bound is a constant times $B e^{-\lambda}\lambda^k/k!$ times the failure probability for independent draws with weights $1/(\lambda q)$.

By [Siegel–Walfisz](https://arxiv.org/html/2011.06627v2#S1) and partial summation, the reciprocal mass in each unit class modulo $t$ is
$$
\lambda/N+O_A\big((\log X)^{-a(A-1)}\big).
$$
Indeed $t$ is bounded by a fixed power of $\log\min I$, and the integrated error is bounded by a constant times $\int_{\min I}^\infty dx/(x\log^A x)$. Take $A$ large enough that the relative error is $o(1/H)$. For at most $4H$ draws the joint density ratio to uniform labels is $1+o(1)$. Thus the failure probability above is $o(1)$ for every retained $k$. Summing gives $o(B)$. Back on the actual distinct primes, each word gives a divisor of $D^2\mid\operatorname{rad}(K)^2$. This proves part 2.

## Why one copy usually fails

The number of choices alone does not rule out a particular target. We count the factorizations reaching it.

Let $\omega_I(h)$ count distinct prime divisors in $I$ and put $w(h)=2^{-\omega_I(h)}$. On the range retained above,
$$
1\le 2^{(1+\delta)H}w(K).
$$
Take $c=t-1$ or $(3t-1)/4$, both at least $t/2$. If $K=de$ and $d\equiv c\bmod t$, put $h=\min(d,e)\le\sqrt X$ and $v=K/h$. For $h=d$ restrict $h\equiv c$. For $h=e$ write $v=tj+c$. In either case $p=4hv-t$.

For each fixed $h$ sieve in $v$ or $j$ as appropriate. Omit primes dividing $14ht(t-14)$ from the base sieve. Independently at each $q\in I$ not dividing $h$, with probability $1/2$ forbid also $v=0\bmod q$. This is a distinct residue and the expected extra survival weight for a pair is exactly $w(K)/w(h)$. The interval length is of order $X/h$ or $X/(ht)$, so all of $I$ is in range. Since $\sum_{q\in I,\,q\mid h}1/q=o(1)$ uniformly, averaging the sieve product introduces a factor at most $\exp(-\lambda/2+o(1))$. After multiplying by $w(h)$ we have the upper bound
$$
\sum_v w(K)\ll B\, H^{O(1)} e^{-\lambda/2}\frac{w(h)}h
$$
over the admissible pairs at $h$, with an additional $1/t$ when $h=e$.

The Euler product gives $W=\sum_{h\le X}w(h)/h\le\exp(H-\lambda/2+O(1))$. For $h=d$ we need
$$
\sum_{\substack{h\le X\\ h\equiv c\bmod t}}\frac{w(h)}h
\ll H^{O(1)}\exp(H-\lambda/2)/t .
$$
If $h$ has a prime factor $r>t$, write $h=rm$. Then $w(h)\le w(m)$, and $r\equiv c/m\bmod t$. The sum of $1/r$ in this class for $t<r\le X$ is $\ll(1+H)/t$ by Brun–Titchmarsh and partial summation, using the trivial bound through $2t$. Summing over $m$ gives the desired bound. Otherwise all factors are at most $t$. The terms $h\le t$ cost at most $2/t$. For $h>t$ multiply factors until a block $b$ first reaches $t$, so $t\le b\le t^2$. Write $h=bm$. For fixed $m$ the class of $b$ is prescribed, costing $O((1+\log t)/t)$ in reciprocal sum. Over all such $m$ the reciprocal sum is $O(\log t)$ by Mertens.

Combining the two orders of $d,e$ and removing the weight, the number of inputs with a hit among the retained primes is
$$
\ll B\,H^{O(1)}\exp\big(((1+\delta)\log2+2a-\theta)H\big)=o(B).
$$
This proves part 1, including divisors with repeated prime factors.

## The pointwise problem

A counterexample can lie in every exceptional set above. In fact full coverage already supplies Type II, so **every** prime failing the complete Type II search must escape the coverage conclusion for every permitted offset. The theorem does not remove any such prime.

For a fixed $p$, factor $K=AB$. Write $S(L)$ for residues of divisors of $L^2$. A miss at $c$ says exactly
$$
S(A)\cap c\,S(B)^{-1}=\varnothing .
$$
This holds for every allocation of the factors, even when $A,B$ share primes. A counterexample needs it at **both** $c=-K,-1/4$ on every row. Distinct nearby offsets have $4(K_t-K_s)=t-s$, so no prime greater than $|t-s|$ can contribute to both. This alone supplies no randomness. To go further we need an arithmetic restriction on the simultaneous missing sets for one integer $p$.

## Sources and scope

[Erdős (1965)](https://users.renyi.hu/~p_erdos/1965-10.pdf) and [Erdős–Hall (1976)](https://users.renyi.hu/~p_erdos/1976-40.pdf) studied coverage by divisors of ordinary integers. See also [their group problem](https://users.renyi.hu/~p_erdos/1976-34.pdf) and [Jiang on the two types, withdrawn](https://arxiv.org/abs/2609.09204v2). The comparison here keeps a prescribed growing offset in a thin family of shifted primes. We make no priority claim.

The [OpenAI ERH manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L497-L516) prompted us to track the common indices in a product before averaging. Here the only calculation needed is a finite second moment with five parity-compatible pairs per index. No tensor theorem, ERH, GRH or abc is assumed.
