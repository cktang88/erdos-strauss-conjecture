# A second route from a smaller nonsquare

[Lean](../ESC/Exchange.lean) · [Canonical input](Origins.md) · [Review](reviews/Exchange.md)

Both branches can start from the same kind of smaller marked solution. One uses its Type II output at $p$. The other uses an output at an auxiliary integer $N$, then transfers to $p$.

Start with a short Type I label $st=4da^2+1$, $4ad\mid s+p$, $0<s<p$. Take $m=\gcd(4ad,p-1)$ and write
$$
m=4nD,\quad a=nA,\quad d=DB,\quad L=AB,\quad p=1+mw.
$$
Such a split exists for $p\equiv1\bmod4$ since $m/4\mid ad$. We have $\gcd(L,w)=1$ and $A\mid L$. Both $s,t$ are $-1$ modulo $m$. Put $s+1=mu,t+1=mv$. Cancelling $m$ gives
$$
muv=LAn+u+v,\qquad L\mid w+u,\qquad mu\le p .
$$
The first identity reads $sv=Nn+u$ with $N=LA$. Since $s+1=4Dun$, it is a Type II label at $N$. Compare [Pasky's compression of I-1](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md#L17-L38), which uses the same weighted identity for counting.

Conversely take $a=nA,d=D(L/A)$ and $z=(w+u)/L$. Then $s+p=4adz$ and $s(zt-a)=ap+z$, yielding a solution at $p$.

Put $g=\gcd(s,u+n)$ and $R=s/g$. The [canonical seed](Origins.md) at $R$ has ordered pair $u,n$ and coefficient $D$. Its output at $N$ gives Jacobi symbol $(N/R)=-1$, so both $R$ and $N$ are nonsquares. Crucially $R\le s<p$ even if $N$ grows. At $p=2521$ the [referee](reviews/Exchange.md) found both $N=3179$ and $N=53$ from genuine short witnesses.

For primes $p\equiv1\bmod12$, `Exchange.exact` proves the following test is equivalent to solvability. Seek an oriented seed with $s=Rg=4Dun-1<p$ giving either event.

* $s\mid u+pn$.
* $4nD\mid p-1$. Write $w=(p-1)/(4nD)$. Some $L\mid w+u$, $A\mid L$ satisfy $\gcd(L,w)=1$ and $s\mid u+LAn$. Indeed $v=(u+LAn)/s$ recovers the auxiliary route.

Ordinary induction on solvability loses the congruence and ordered factors. The [local obstruction](LocalProduct.md) also limits deductions from prescribed nonresidue signs. The open question is how the **ordinary integer** $w+u$ and its actual factorization can force one of these events.

## What a change of ordered factors can buy

Here is a paper consequence at the same offset. For a prime $p=4M+1$ write $j=nDu$, $s=4j-1$, $X=M+j$, $L=AB$ and $w+u=Lk$. Thus $X=nDLk$. The mark is equivalent to
$$s\mid k+pnA.$$
Indeed
$$4nDk(u+nLA)=(s+1)k+(p+s)nA.$$
Since $k\mid w+u$ and $p+s=4nD(w+u)$, a common prime of $k,s$ would divide $p$ and $s<p$. Hence $4nDk$ is a unit modulo $s$.

Reduce $k/(nA)$ to $a/b$ by dividing both entries by $h=\gcd(k,nA)$. Then $s\mid a+pb$ and $X=DBh^2ab$. If $ab\mid M$, we get $ab\mid j$ and a direct seed with ordered pair $a,b$ and coefficient $j/(ab)$ by [normalization](../ESC/Origins.lean). Conversely, this same rational ratio can produce a direct label at this same $s$ only if $ab\mid j$, since every integral presentation is a common multiple of the reduced pair. Thus the precise test for direct reuse of this ratio is
$$ab\mid\gcd(M,j).$$
This does not exclude a different ratio giving the same residue. It explains why reducing a ratio alone cannot force a new hit. For the first example at $2521$ the reduced ratio is $4/3$ and $12\nmid6$. The example still has solutions.
