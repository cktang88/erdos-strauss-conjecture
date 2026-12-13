# Referee check of the exchange

**Pass.** I replayed [Exchange.lean](../../ESC/Exchange.lean) at SHA-256 prefix `ca0d9c8532ab` against [Origins](../../ESC/Origins.lean) at `c5f300a48945`. All five public theorems use only `propext`, `Classical.choice` and `Quot.sound`. The refinements and examples below are on paper.

## What descends

With $m=4nD$, $s=mu-1$, $t=mv-1$, $N=LA$, the row says $sv=u+Nn$, equivalently $st=mNn+1$. The mark $L\mid w+u$ is exactly $mL\mid s+p$. The condition $A\mid L$ allows recovery of the integer coefficient $DL/A$ on the original side. The gcd normalization is correct because $\gcd(mL,p-1)=m\gcd(L,w)=m$.

The auxiliary marked input in [Origins](../Origins.md) has $g=\gcd(s,u+n)$ and $R=s/g$. The inequality $R\le Rg=s<p$ always holds. The new target $N$ can exceed $p$ and $s$ can exceed $N$. The auxiliary proof gives $\operatorname{Sol}(N)$ and a particular mark, without assuming primality or a short-search cutoff at $N$. At a prime $p\equiv1\pmod{12}$ the theorem `exact` is an existential disjunction. It neither classifies every representation nor asserts disjointness. Proving $\operatorname{Sol}(R)$ by induction alone would not give a seed with the necessary orientation, much less $L\mid w+u$.

## The least possible auxiliary target at a given divisor

Put $p=4M+1$, $1\le j\le M$, $s=4j-1$, $X=M+j$ and $G=\gcd(M,j)=\gcd(X,j)$. There is a route with this $s$ exactly when the [fixed Type I test](../../ESC/Completion.lean) has a witness
$$
\rho\mid X^2,\qquad s\mid j+\rho.
$$
For each such $\rho$, the **least possible $N$** among routes representing that divisor is
$$
N_{\min}=\frac{\rho}{\gcd(\rho,G^2)}.
$$

Indeed a route gives $c=nD$, $j=cu$, $M=cw$ and $\rho=cnN$. Here $cn\mid G^2$ and $N=LA\mid (X/c)^2$ because $A\mid L\mid X/c$. Multiplying $sv=u+Nn$ by $c$ gives the required congruence. Thus $N_{\min}\mid N$.

Conversely take $c=\gcd(\rho,G)$, $n=\gcd(\rho/c,c)$ and $D=c/n$. Then $cn=\gcd(\rho,G^2)$. Put $N=\rho/(cn)$, $w=M/c$ and $u=j/c$. For each prime, write $e,g$ for its valuations in $\rho,G$. Its exponents in $c,N$ are $\min(e,g),\max(e-2g,0)$. When the latter is positive, $v(X)>g$ since $\rho\mid X^2$, so $v(M)=g$ since $G=\gcd(X,M)$. Therefore $N\mid(X/c)^2$ and $\gcd(N,w)=1$, including at repeated prime powers. Set $L=\gcd(N,X/c)$ and $A=N/L$, giving $A\mid L$. Cancel $c$ modulo $s$ to obtain $v=(u+nN)/s$ integral. The other route conditions follow from $j\le M$. This proves attainability and minimality.

## Examples

The following tuples are in the order $(L,A,n,D,w,u,v)$. Each comes from a tight Type I witness.

| $p$ | Tuple | $(s,t)$ | $R$ | $N$ |
|---:|---|---|---:|---:|
| 2521 | $(53,1,3,1,210,2,7)$ | $(23,83)$ | 23 | 53 |
| 2521 | $(187,17,1,1,630,118,7)$ | $(471,27)$ | 471 | 3179 |
| 7561 | $(949,73,1,1,1890,8,2235)$ | $(31,8939)$ | 31 | 69277 |

In the first case $23<53<2521$ and $23\mid2+53\cdot3$ but $23\nmid3+53\cdot2$. At each displayed $s$ I enumerated the divisors of $X^2$ satisfying $s\mid4\rho+1$. The three singleton results are $477,3179,69277$, with $G=6,2,2$ respectively. Thus neither of the last two cases admits **any** replacement route with $N<p$ keeping the same $s$. The last also has $s<t$. This does not refute the possibility of finding a different label at the same prime.

## Using failure of the incoming branch

For a route, $J(N,p)=J(N,s)=-1$. Indeed $4\rho\equiv-1\pmod s$ yields $J(\rho,s)=-1$. Split $\rho$ into two divisors of $X$. For each, [sign_flip_modulus](../../ESC/Remaining.lean) preserves the symbol from $s$ to $p$ since $p+s=4X$. The removed factor $cn$ is a product of two divisors of $G$, each of positive character at both moduli.

If $\rho\mid Xj$ and $j\mid X\rho$, then $z=Xj/\rho$ divides $X^2$ and $s\mid X+z$ since $\rho(X+z)=X(\rho+j)$ and $\gcd(s,\rho)=1$. Thus [FixedAt](../../ESC/Transfer.lean) already gives Incoming for these primes. In particular if Incoming fails and $j\mid M$, then $G=j$ and $N_{\min}$ **cannot divide** $X/G$, since that would force both divisibilities. As $N_{\min}\mid(X/G)^2$, this forces a repeated prime in $N_{\min}$. A useful next test is to exploit this excess exponent at another offset. Simply minimizing $N$ reproduces the same fixed-divisor existence question.

The refreshed comparison used [Dahan's reconstruction](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3178-L3205), [Adeel's Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Pasky's AI archive](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a) and the [finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). OpenAlex and arXiv searches included [the pointwise comparison](https://arxiv.org/abs/2609.09204v2). No external theorem was used to force marks.
