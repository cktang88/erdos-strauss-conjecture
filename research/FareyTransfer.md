# An isolated lift across consecutive arithmetic rows

[Lean](../ESC/FareyTransfer.lean) · [Two levels](FareyPath.md) · [Sieve used below](FreshBarrier.md)

## A rigidity theorem in Lean

Fix $p+R=4X$ with $R>0$. Keep $u$ in the ordered Farey test
$$
0<t\le b,\qquad b+t=Ru,\qquad p+R=Bb,\qquad 4t\mid B.
$$
By `product` the last two conditions with existential $B$ mean $bt\mid X$. Write $X=btD$. Then $r=t^2D$ satisfies
$$
r\mid X^2,\qquad R\mid X+r,\qquad r\le X,\qquad br=Xt.
$$
This is `small`. If $b,t$ are coprime and $r$ is the **only** divisor satisfying the first three conditions, `classify` gives **all** ordered lifts at $R$ exactly as
$$
(bk,tk,uk),\qquad k>0,\quad k^2\mid D.
$$
Indeed the last identity forces the same ratio, then divisibility demands the square. In particular no shift of denominator at this offset can decrease $u$. If $D$ is squarefree no other ordered lift exists.

## Isolating a solution on paper

Fix any integer $K\ge1$. There exist arbitrarily large offsets $R\equiv3\bmod4$ for which infinitely many primes $p\equiv1\bmod840$ have all the following properties.

* There is exactly one ordered lift at $R$, with $b>t>K$, $u>K$ and $b>R$. It uses the first level.
* For $0<|i|\le K$ neither $X_i=(p+R+4i)/4$ nor $Y_i=(p(R+4i)+1)/4$ has even two divisors opposite modulo $R+4i$. This holds also for $Y_0$.
* At every denominator $1\le m\le K$ or $0<|m-b|\le K$ or $0<|m-t|\le K$, both quotient lifts fail. At the quotient $B=4X_0/b$ and within $K$ of it, the indicated solution is the only ordered one.

Thus even actual solutions can be isolated in all three coordinates. This limits attempts to propagate a hit to nearby offsets, denominators or quotients, or to replace a first lift by a second. It gives **no** failure of QuickII and does not exclude hitting remote rows.

### Choosing the residue classes

Take a fixed prime $H>\max(K,100)$ and a fixed $W>8K+2H+10$. Put $R_i=R+4i$. Choose arbitrarily large $R$ congruent to $4H-1$ modulo sufficiently high powers of every prime through $W$, so $(R_i+1)/4$ has exactly the valuations of $h_i=H+i$ there. Require $p\equiv1$ to these same powers and modulo all $R_i$. This gives $h_i$ as the entire part supported through $W$ in each row. No larger prime dividing any $R_i$ divides an $R_j+1$, since it would divide $4(j-i)+1$.

Choose primes $t,b$ with
$$
t>\max_i R_i^2,\quad b>2t+KR,\qquad t\equiv2,\quad b\equiv-2\pmod R.
$$
At every prime $v>W$ dividing some $R_i+1$, require both primes to avoid the classes $-j$ for $|j|\le K$. These moduli are coprime to $R$ and there are enough classes. Also avoid these classes for $b$ modulo $t$. Both primes can be chosen $\le R^{O_K(1)}$ by [Linnik's theorem](https://arxiv.org/abs/0906.2749) on the resulting progressions. To enforce a lower bound $L$ first adjoin a fresh prime between $2L$ and $4L$ larger than the prime factors already used, and prescribe residue $-1$ there.

Impose $p\equiv-R$ modulo $t,b$, lifting separately to their squares so that each divides $X_0$ exactly once. Neither occurs in another row by the size bounds on differences and $R_iR-1$. For every denominator $m$ in the third bullet impose $p\equiv1\bmod 4m$. No such $m$ is divisible by $t$ or $b$. By construction no prime $>W$ in these extra moduli divides any $R_i+1$. Every such $m>1$ has quotient divisible by 4, and at 1 the quotient is 1 modulo 4. Both lifts therefore fail. At $b$ only $B$ can work because $R<b$. For $|B'-B|\le K$ any ordered lift at $B'$ has $p/B'<m\le p/(B'-2)$. Since $p=Bb-R$ with $b$ fixed and $B$ tending to infinity, only $m=b$ can occur.

Finally include every remaining prime through $\max_i R_i^2$ in the progression modulus $M$, requiring $p$ to avoid zero and the roots of the row forms. This is possible since these remaining primes exceed $W$. The resulting progression is reduced. For each row $F$ let $A_F=h_i$, except $A_{X_0}=Htb$, and put $U_F=F/A_F$. All $U_F$ are integral and coprime to $M$. At primes outside $M$ the $4K+2$ roots are distinct and nonzero by the difference and product bounds.

### The exceptional central row

First consider only divisors using $U_F$ as a whole block or omitting it. In an ordinary row $U_F\equiv(4h_i)^{-1}\bmod R_i$ since $p\equiv1$ there. Each block residue multiplied by $4h_i$ is therefore $4h_i d$ or $d$ with $d\mid h_i$. Opposite pairs are impossible as $8h_i^2<R_i$ for sufficiently large $R$. In the central row write $U=U_{X_0}$. Here $U\equiv-1/(16H)\bmod R$. The block residues are
$$
\{1,H\}\{1,2,-2,-4\}\{1,-1/(16H)\}.
$$
For sufficiently large $R$ the opposite pairs in this fixed rational list are exactly those obtained by swapping $t$ and $b$ while retaining identical choices of $H,U$. Indeed absolute values in each group are distinct except for the two signs of 2, and the groups scaled by $1,H,1/(16H),1/16$ have disjoint absolute values. Consequently the divisors $r\mid X_0^2$ with $R\mid X_0+r$ using exponents constant on $U$ are exactly $t^2HU,b^2HU$. To see this, split $r=VW$ into block divisors of $X_0$, so $V,X_0/W$ are opposite since $W$ is a unit. Only $t^2HU$ is small. With squarefree $U$ the Lean classification gives the unique lift with $u=(b+t)/R$.

### Removing all other choices

Use the [reviewed sieve](reviews/FreshBarrier.md) with $f=4K+2$ and $R$ fixed before $Z\to\infty$. It leaves $\gg_f Z/(\varphi(M)(\log Z)^{f+1})$ primes $Z<p\le2Z$ for which the $U_F$ are squarefree with all prime factors above $Z^{\delta(f)}$. The hypotheses used there are precisely the integrality, coprimality and distinct roots checked above. The largest prime in $M$ is $R^{O_K(1)}$, so omitting its primes in the upper sieve costs at most $O_K((\log R)^{f+1})$ by Mertens.

For any unwanted $r\mid F^2$ with $R_i\mid F+r$, two primes of $U_F$ have distinct exponents in $r$. Fix the other factors, exponents and the divisor of $A_F^2$. Modulo $R_i$ the product of those two primes is fixed since $F\equiv1/4$ and $A_F$ is a unit. The ratio calculation of [FreshBarrier](FreshBarrier.md#removing-accidental-opposite-pairs) constrains the first prime to at most $2^{\omega(R_i)}$ classes, also for exponent difference two. The same upper sieve and reciprocal sums thus delete a proportion at most
$$
\ll_K (\log R)^{f+1}\sum_F \tau(A_F^2)2^{\omega(R_i)}/\varphi(R_i)=R^{-1+o(1)}
$$
since $\tau(A_F^2)$ is bounded in terms of $K$. This proves simultaneous isolation for arbitrarily large $R$. The infinite-family argument uses standard distribution and sieve results outside Lean. Nothing is uniform in growing $K$.

### Refresh

The December 13 UTC search covered [ceiling continued fractions v3](https://arxiv.org/abs/2605.04551v3), [Dahan](https://arxiv.org/abs/2611.08717), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [OpenAI](https://github.com/openai/math/blob/main/history.md), [Pasky](https://github.com/pasky/erdos-straus), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/91ef9392639e68c097af2cf242dca29322aa7443), [the new quarter-barrier companion](https://github.com/planicrand/erdos-straus-depth-lean/tree/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8), [Di Vito](https://github.com/DiVitoTommaso/egyptian-fractions-depth/tree/175b2921309137a98f9bc0351b0752f479b43ae5) and [the solver notebook project](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). The ceiling paper models cumulative failure probabilistically. The argument here concerns prescribed local successes and exclusions and assumes no probabilistic model.
