# A forced proper split even with unrestricted coordinates

**Paper result.** In either linear equation
$$
\mathrm I:\ p(k+b)+u=4udkb,\qquad
\mathrm {II}:\ pk+b+u=4udkb
$$
allow **all** positive integers $k,b$. The result below applies simultaneously to all $1\le u,d\le C$, including every small $u$ and $d$ of negative character. It complements the [linear obstruction](SparseSigns.md), which allowed unbounded $d$ but bounded $ku$. The [previous quadratic construction](NormSwitch.md) started from a fixed list of misses at one prime. Here the list need not have such a starting prime.

There is an absolute $\eta>0$. Prescribe a nonempty finite set $S$ of primes above 7 with $\sum_{q\in S}q^{-1/6}<\eta$ and **any** integer $C\ge\max S$. There is a reduced progression of solvable Mordell primes $p>C$ with exactly $S$ negative through $C$, and a cutoff $Y>C$ depending only on $C$, with the following properties.

* Unconditionally, every solution on the indicated range splits the part above $Y$ of $p^2+4u^2d$ in I, or of $p+4u^2d$ in II. The split is proper, with each of the two factors carrying a nontrivial share. This statement does not assume full QuickII failure.
* Assuming [Schinzel's hypothesis H](https://doi.org/10.4064/aa-4-3-185-208), infinitely many of these primes admit neither equation anywhere in this range. At the same primes one can require that both targets $-1,-p$ miss for all primitive linear pairs $ku\le C$ as in SparseSigns. Thus if $u\le C$, Type I requires **each** of $ud,uk,ub$ to exceed $C$, and Type II requires $ud,uk>C$. If one asks only for the Type II exclusion and the primitive linear-pair exclusions, Dickson's conjecture suffices.
* For bounded $u$ the simultaneous barriers still leave $k,b,d$ all free to grow together. They do not exclude a universal argument using a fixed negative $u$ and unbounded $d$ as well as unbounded coordinates.

For example at $u=d=11$ the modulus is 484. At $p=2521$, direct divisor enumeration of $p^2+5324=3\cdot5\cdot23\cdot103\cdot179$ and $p+5324=3\cdot5\cdot523$ gives neither target ($-p$ on the first, $-1$ on the second). At $p=4201$, $p^2+5324=155\cdot113895$ gives $k=9,b=244$ in I. Both primes are 1 modulo 840 with least nonresidue 11. These examples check the local test only.

## A counting lemma with a multiplier

Let $A,B,R$ be fixed positive integers, $X=A^2B$, $T=ABR$. The number of positive tuples $x,y,m,n$ satisfying
$$
n(4xym-1)=R(Xx+m)
$$
is at most $T^{4/5+o(1)}$, uniformly in the parameters. This adapts the [two-fifths count](reviews/Switch.md) without assuming the same coefficient on $m$ and $n$.

If $m\ge Xx$, then $nxy\le2R/3$ since $4xym-1\ge3xym$. Pick the two smallest of $n,x,y$, whose product is at most $R^{2/3}$. Put $D=4nxy-R=(RXx+n)/m>0$. Given $n,x$ it divides $RXx+n$. Given $n,y$ it divides $R^2X+4n^2y$, by multiplying the preceding multiple by $4ny$. Given $x,y$ it divides $4RXx^2y+R$ similarly. Each divisor determines the third variable and $m$.

Otherwise $nmy\le2RX/3$. Write
$$
D=4nmy-RX=(Rm+n)/x,\quad W=(R^2X)^{2/5},\quad z=\max(n,m),\quad w=\min(n,m).
$$

1. If $D\le W$, enumerate $D$ and the ordered factorizations of $(RX+D)/4$. These determine $x$.
2. If $z\ge RX/W$, enumerate $wy\le W$. Given $n,y$, $D$ divides $R^2X+4n^2 y$. Given $m,y$, it divides $4Rm^2y+RX$. This recovers $z,x$.
3. In the remaining case
$$
x\min(w,y)\le (2Rz/W)\sqrt{RX/z}\le 2R^2X/W^{3/2}=2W.
$$
Given $x,m$, $n$ divides $R(Xx+m)$. Given $x,n$, $m$ divides $RXx+n$. Given $x,y$, factor
$$
(4xyn-R)(4xym-1)=R(4Xx^2y+1).
$$
Both factors are positive by the equation. Each choice determines the remaining entries.

The number of ordered pairs of product at most $V$ is $O(V\log(2V))$. All factorizations above have polynomially bounded arguments in $T$, and the divisor bound absorbs their costs. Since $W\le T^{4/5}$, the estimate follows.

## The split forced by local conditions

Put $h=1+4u^2d$, $M=4ud$, $F_i=p^i+4u^2d$ for $i=1,2$. The two factorizations are
$$
F_2=(Mk-p)(Mb-p),\qquad F_1=(Mk-1)(Mb-p).
$$
In I positivity follows from $(Mk-p)b=kp+u$ and its reverse. In II use $(Mk-1)b=kp+u$. In particular each factor is in class $-p^j\pmod M$ for $j=0$ or 1.

For each $q\in S$ choose a $q$-adic unit $c_q$ independently under Haar measure conditioned on nonsquare reduction. Exclude the countably many exact zeros $c_q^i+4u^2d=0$. Eventually $p$ will match these units to any needed finite precision and be 1 at the relevant powers of every other small prime. Write $F_i=(h/H) P U$ where $H$ is the part of $h$ supported on $S$, and $P$ the part of $F_i$ there. The remaining factor $U$ will be the part above $Y$.

If a factorization does not properly split $U$, one side $t$ divides $(h/H)P$. Write $t=R\delta$ with $R\mid P$ and $\delta\mid h/H$. For its exponent $j=1$ take $A,B$ to be the parts of $u,d$ supported on $S$ respectively, allowing common primes. For $j=0$ take $A=B=1$. Set $x=u/A$, $y=d/B$. In either case
$$
4xy\mid t+1,\qquad t=4xym-1
$$
for some positive $m$, since $p\equiv1\bmod4xy$ when $j=1$. Also $\delta\mid h=1+4Xx^2 y$ with $X=A^2B$. The identity
$$
m h-Xx t=m+Xx
$$
gives $\delta\mid m+Xx$. Consequently $n=(m+Xx)/\delta$ satisfies the counting lemma.

Each such tuple prescribes $c_q\equiv-t$ modulo the full $q$-part of $AB$, where $j=1$ if $AB>1$. Independently, $R\mid F_i$ prescribes at most two classes for $c_q$ modulo each prime power in $R$ by simple-root lifting. Indeed $(R,ud)=1$, as $P$ is supported on odd places where $p$ is a unit and $R\mid p^i+4u^2d$. These locations are disjoint from $AB$.

When $T=ABR=1$, $t\mid h$ and $t\equiv-1\bmod4ud$. This is impossible. We have $t\equiv3\bmod4$, and $4du^2\equiv-1\bmod t$ gives $(d/t)=-1$. Yet each odd prime $r\mid d$ gives $(r/t)=(-1/r)(t/r)=1$, and if $d$ is even then $t\equiv7\bmod8$ gives the same sign for 2.

For $T>1$ a tuple costs at most $6^{\omega(T)}/T$ in probability. The number of allocations $ABR=T$ is $T^{o(1)}$. With the counting lemma the total over both equations and both target exponents is at most
$$
O\left(\sum_{T>1,\ \mathrm{supp}(T)\subseteq S} T^{-1/6}\right)
=O\left(\prod_{q\in S}(1-q^{-1/6})^{-1}-1\right).
$$
This is arbitrarily small for sufficiently small $\eta$. The same selection can also avoid the bad local classes of [SparseSigns](SparseSigns.md), whose total cost is bounded by the analogous sum at exponent $1/4$. The local units are fixed before choosing the cutoff.

## Simultaneous specialization

Fix $Y=100(C+1)^4$. Match the chosen units at $S$ to preserve all required valuations of the $F_i$, all moduli $M$, and the analogous finite list for SparseSigns. At each other prime through $Y$ require $p\equiv1$ to precision exceeding all valuations of $Mh$ and of the analogous products for the linear list. Since $h\le Y$, the part of $F_i$ supported through $Y$ is exactly $(h/H)P$. In particular the local argument applies with actual divisors, even without a prime-values conjecture. In each factorization both sides must have gcd with $U$ strictly between 1 and $U$.

Set $J=Y+1$ and choose a fresh prime $L>J^2+JC+2Y$ congruent to $-1\bmod4J$ by Dirichlet. Impose $p\equiv-J\bmod L$. Then $F_i\not\equiv0\bmod L$ for both $i$, and $kp+u$ is nonzero there for the tested linear pairs since $u\le C<J$. This gives a reduced progression with a Type II divisor $L$ on the pair $(k,u)=(1,J)$, and Dirichlet gives infinitely many primes. Reciprocity supplies precisely the stated signs.

For the conditional conclusion take the progression parameter and ask for simultaneous prime values of $p$, all $U$, and the corresponding linear cofactors from SparseSigns. Retain one form for each distinct $4u^2 d$. The quadratic forms in the progression parameter are irreducible over the rationals by their negative discriminants. The affine forms have distinct roots after merging duplicates, including any repeated for the linear list. All leading coefficients are positive and all forms have integer coefficients by the chosen precisions. At primes dividing the progression modulus they are units by construction. At any other prime the progression slope is a unit and the prime exceeds the sum of degrees. This proves admissibility. Hypothesis H supplies infinitely many simultaneous values. For only $F_1$ and the other linear forms use Dickson instead.

Finally, if $ku\le C$ then $(Mk-p)b=kp+u$ or $(Mk-1)b=kp+u$ gives one of the forbidden primitive linear hits. If $g=(k,u)>1$, its divisor on the left is prime to $g$ since $p>C$. Divide the right side by $g$ and retain the divisor with the smaller modulus. The same argument applies at $ub\le C$ in I by exchange. This proves the combined statement.

## Refreshed sources

The [latest arXiv revision query](https://export.arxiv.org/api/query?search_query=all:%22Erdos-Straus%22&sortBy=lastUpdatedDate&sortOrder=descending) returned [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) and [Jiang v2, withdrawn](https://arxiv.org/abs/2609.09204v2) on counting. The OpenAlex request returned 429. I checked the GitHub records for [the divisor-residue project](https://github.com/pottertech/erdos-straus-divisor-residue/tree/49192c51c072ccb1b2765373a56bd2ccf4b9377c), [AI proof catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [Adeel's latest commit](https://github.com/Adeel-19U/erdos-straus-lean/commit/60029e42c19e11d5cec2a2b1011456d90c461233) and [solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). The new Adeel change concerned Erdős 7. No imported result from these repositories is needed.
