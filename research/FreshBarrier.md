# Distinct large negative factors can coexist with failure on both rows

[Two tests](Negative.md) · [Second prime](SecondPrime.md) · [Conditional bounds](../ESC/OpenAITransfer.lean) · [Earlier sieve](Adaptive.md)

Here is an unconditional argument on paper. For every **fixed** positive integer $B$ there are arbitrarily large primes $q$ with the following property for infinitely many primes $p\equiv1\pmod{840}$. The least quadratic nonresidue at $p$ is $q$. Write
$$X_t=(p+t)/4,\qquad K_t=(pt+1)/4.$$
Take every $0<t<4Bq$ with $t\equiv3\pmod4$ and $q\mid X_tK_t$. This gives the first $B$ offsets of each progression, $2B$ distinct offsets in total. At **each** of them the following statements hold.

1. Neither $pX_t$ nor $K_t$ has a pair of divisors adding to zero modulo $t$. This allows arbitrary pairs, even if their product does not divide the row.
2. Of $X_t,K_t$, exactly one contains $q$, and that row contains a second negative prime larger than $p^{\delta_B}$ for a constant $\delta_B>0$. These large primes are distinct across all $2B$ offsets.
3. With $h=(t+1)/4$ we have the exact value
   $$\operatorname{rad}(X_tK_t)=X_tK_t\,\operatorname{rad}(h)/h^2\gg_{B,q}p^2.$$
4. Switching from either row to **any smaller positive offset** congruent to 3 modulo 4 on either row via a shared negative factor cannot leave the list.

Thus selecting one fresh factor per row, even imposing large radical and closing under all these decreasing moves, need not supply the opposite pair. The primes constructed below are solvable. $B$ is chosen **before** $q$. The result does not address $B=q$, larger adaptive lengths, upward moves, or primes satisfying all of [Core](../ESC/Leaves.lean).

## Selecting the local data

For large $Y$, start with pairs $(q,c)$ where $Y<q\le2Y$ is prime, $q\equiv3\pmod4$, and $c$ is a nonsquare modulo $q$ different from $-1$. There are $\gg Y^2/\log Y$ pairs by the prime number theorem in progressions. For a candidate $p\equiv c\pmod q$, the two offset progressions are
$$t\equiv-c,\ -c^{-1}\pmod q,\qquad t\equiv3\pmod4.$$
They are disjoint as $c^2\ne1$. Delete pairs permitting any of the selected offsets $t\le\sqrt Y$, at cost $O(Y^{3/2})$ since each $t$ fixes at most two $c$ per prime. For remaining offsets $q$ divides neither $t$ nor $h$.

Impose the following local exclusions, for every selected $t$, $d,e\mid h$ and $i=1,2$.
$$d q^i+e\not\equiv0\pmod t.$$
For any fixed $t<8BY$, $d,e,i$, the coefficients are units modulo $t$ and at most $2^{\omega(t)}$ classes of $q$ fail, by the root bound modulo odd prime powers. Each possible $q$ fixes at most two $c$. Summing the number deleted over $t$ costs at most
$$O\left(\sum_{3\le t<8BY,\ t\equiv3\pmod4}\tau(h)^2 2^{\omega(t)}(Y/t+1)\right)=Y^{1+o(1)}.$$
Here and below all estimates in $Y$ fix $B$. Fix a surviving pair.

Put $L=4Bq$. Lift $c$ modulo $q^2$ to keep $q^2$ out of all marked rows. Each of the $2B$ offsets forbids just one lift since the slope is a unit modulo $q$. Use any further lift modulo $q^3$. For every other prime $v\le L^2$ impose $p\equiv1\pmod{v^j}$ with $v^j>16L^2$. At one further prime $R\equiv3\pmod4$, $L^2<R<2L^2$, impose $p\equiv-4\pmod R$. Such $R$ exists for large $L$ by the prime number theorem in progressions. This gives a reduced class $p\equiv P\pmod M$, with $M$ the product of the specified prime powers. Every sufficiently large prime in it has the required least nonresidue by reciprocity, including the supplement at 2. Also $R\mid p+4$ is a [dual Type II hit](TwoShift.md) at index $(R+1)/4$ with divisor 1.

For each of the $f=4B$ forms $F=X_t,K_t$, put $A_F=hq^{[q\mid F]}$ and $U_F=F/A_F$. These are positive integral affine cofactors on the progression. Indeed $X_t=h+(p-1)/4$ and $K_t=h+t(p-1)/4$ have the valuations of $h$ at every prime of $M$ except $q,R$, with enough powers at 2 after division by 4. At $q$ the lifts fix valuations. At $R$ the numerators reduce to $t-4$ or $1-4t$, nonzero residues. Hence each $U_F$ is coprime to $M$. At primes $v\nmid M$, the roots in $p$ of the cofactors are the $f$ distinct nonzero classes $-t,-1/t$. Distinctness follows because differences and cross-products $ts-1$ have absolute value below $L^2<v$.

## Sieving and prime support

The estimates follow the [reviewed sieve argument](reviews/Adaptive.md), with both families now included and the extra cross-product exclusions in $M$. Here are details to check uniformity. Let $Z<p\le2Z$, with $Y$ fixed first and $Z$ arbitrarily large. Set $z=Z^\delta$ for sufficiently small fixed $\delta=\delta(f)>0$. The number of primes on this progression for which every $U_F$ is free of prime factors $\le z$ is
$$\gg_f Z/(\varphi(M)(\log Z)^{f+1}).\tag{1}$$
Indeed, on primes in this progression the local sieve densities for $v\nmid M$ are $f/(v-1)$. Mertens gives dimension $f$, uniformly on omitting the primes of $M$. The lower fundamental lemma at level $Z^{1/3}$ applies for sufficiently small $\delta(f)$. For squarefree $d$ coprime to $M$, the remainder is bounded by $f^{\omega(d)}E(Md)$ with $E$ the largest prime-count discrepancy among reduced classes on this interval. Bombieri–Vinogradov bounds the unweighted sum by $O_A(Z/(\log Z)^A)$ for arbitrary fixed $A$ since $M$ is fixed. The sum weighted by $f^{2\omega(d)}$ is $O_f(Z(\log Z)^{O_f(1)})$ by trivial progression counting and the Euler product. Cauchy–Schwarz gives the required error. See [Koukoulopoulos, Theorems 18.9 and 18.11](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf).

We may discard all cases with a repeated prime factor $r>z$ in some $U_F$. Since $U_F\ll_{B,q} Z$, summing $O(Z/r^2+1)$ for $z<r\ll_{B,q}\sqrt Z$ costs $o_{B,q}(Z/(\log Z)^{f+1})$. The surviving cofactors are squarefree and pairwise coprime by distinct roots. Their factors avoid every $A_F$. This proves the radical identity.

At each marked offset $p\equiv1\pmod t$. For $X_t$ its symbol at $p$ equals $(t/p)=(p/t)=1$ by reciprocity. For $K_t$ it equals 1 directly. Since $h$ is positive in character and $q$ negative, every marked $U_F$ has negative character. Its negative prime factor exceeds $z>p^{\delta/2}$ eventually. For a smaller offset $s$, sharing such a factor would require it to divide $t-s$ or $ts-1$, both too small. The only other possible shared negative prime is $q$, which leads to another selected offset. A negative composite factor includes a negative prime, proving the closure assertion as well.

## Removing accidental opposite pairs

Modulo $t$, $p\equiv1$ and $F\equiv h$ for both forms. Thus it suffices to exclude opposite pairs of divisors of $F$, as adjoining the prime $p$ to $X_t$ adds no residues. A pair $a,b$ gives a divisor $D=a(F/b)$ of $F^2$ with $D\equiv-F\pmod t$. Write
$$D=d\prod_{r\mid U_F,\ r\ \mathrm{prime}}r^{e_r},\qquad d\mid A_F^2,\quad e_r\in\{0,1,2\}.$$
When all $e_r$ agree, $D$ can be split into two divisors of $F$, using $U_F$ only as a whole block in each divisor. Those two factors $V,W$ give opposite divisors $V,F/W$ since all divisors are units modulo $t$. But the residues of the block divisors of $F$ lie in
$$\{e:e\mid h\}\{1,q,q^{-1}\},$$
as $U_F\equiv q^{-[q\mid F]}\pmod t$. No two are opposite by the local exclusions and $2h<t$.

Otherwise write $U_F=m r l$ with primes $r,l>z$ carrying unequal exponents $a,b$. Fix $F,m,d,a,b$ and the remaining factor $d'\mid m^2$ of $D$. The two fixed residues $mrl\equiv U_F$ and $dd'r^al^b\equiv-h\pmod t$ constrain $r^{a-b}$ to a single unit class. There are at most $2^{\omega(t)}$ possibilities for $r\bmod t$.

For fixed $m,r$, the requirement $mr\mid U_F$ leaves one progression of modulus $Mmr$, with length parameter $T=Z/(Mmr)> Z^{\delta/2}$ eventually since $l>z$ and $U_F\ll_{B,q}Z$. Apply the upper fundamental lemma to $p,U_F/(mr)$ and all other $U_G$, through $y=Z^{\delta/C_f}$ with $C_f$ sufficiently large. All sieving primes outside $M$ are coprime to $mr$ and see $f+1$ distinct roots, now including zero. At level $Z^{\delta/4}$ the rounding errors sum to $O_f(Z^{\delta/4}(\log Z)^{f+1})$. Mertens, omitting only primes through $L^2$ and $R$, gives an upper bound
$$\ll_f T\left(\frac{\log(2Y)}{\log Z}\right)^{f+1}.$$
There are $O_f(1)$ prime factors of $m$ with multiplicity, so $\tau(m^2)\ll_f1$. Its reciprocal sum over the rough values is bounded by the Mertens product over $(z,O_{B,q}(Z)]$, bounded in terms of $f$ for sufficiently large $Z$. For fixed $Y$ the prime number theorem in progressions bounds the reciprocal sum of the possible $r$ by $O_f(2^{\omega(t)}/\varphi(t))$, uniformly over the finitely many sets of classes. Dividing by (1), the fraction discarded is
$$\ll_f (\log(2Y))^{f+1}\sum_F \frac{\tau(A_F^2) 2^{\omega(t)}}{\varphi(t)}\le Y^{-1/2+o(1)}.$$
Here $A_F=O_B(Y^2)$ and $t>\sqrt Y$. Taking $Y$ large first leaves infinitely many primes as asserted.

## Relation to other work

The upper-sieve deletion adapts [Bebeshin](https://doi.org/10.5281/zenodo.24618672) and the earlier [adaptive shifts](Adaptive.md). The extra restrictions concern both rows at both kinds of marked offsets, squarefree cofactors and closure under decreasing switches. The [OpenAI abc and Jacobsthal comparison](reviews/OpenAITransfer.md) gives the motivation. Neither external result is used in this proof. A fixed Jacobsthal window fits the theorem by taking $B$ at least its length before choosing $q$.

The December 12 Chicago search included [Dahan](https://arxiv.org/abs/2611.08717), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [Pasky's AI archive](https://github.com/pasky/erdos-straus), [Di Vito's depth work](https://github.com/DiVitoTommaso/egyptian-fractions-depth), [the Lean sieve project](https://github.com/Adeel-19U/erdos-straus-lean), and [the finite notebook](https://github.com/Tne-max/erdos-straus-solver). These are source comparisons only. This argument forces local misses on solvable inputs and supplies no exception to Erdős–Straus.
