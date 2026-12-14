# Which changes of label lower the auxiliary target?

[Minimum.lean](../ESC/Minimum.lean) proves the minimum from the [exchange review](reviews/Exchange.md), a spacing obstruction, and a sufficient rule for actual descent. All the general results here concern ordinary natural numbers. They require neither primality nor GRH.

## Minimum and invariance

Write $p=4M+1$, $1\le j\le M$, $s=4j-1$, $X=M+j$ and $G=\gcd(M,j)$. A divisor $\rho$ is marked at $j$ when $\rho\mid X^2$ and $s\mid j+\rho$. In [Exchange](Exchange.md) the corresponding routes have $j=nDu$, $\rho=n^2DN$, $N=LA$. The theorem `marked_iff_minimum` proves that a mark gives a route attaining
$$
T_M(\rho)=\frac{\rho}{\gcd(\rho,M^2)}
          =\frac{\rho}{\gcd(\rho,G^2)},
$$
and that this target divides every target for the same mark. The converse follows by projecting any route. The equality uses $\rho\mid X^2$ and $\gcd(M^2,X^2)=G^2$. In particular the **minimum is independent of the label**. For positive $\rho$, `leastTarget_dvd_iff` gives $T_M(\rho)\mid N$ exactly when $\rho\mid M^2N$. Thus replacing $\rho$ by a multiple, even at another label, cannot decrease the minimum.

For attainment, take $c=\gcd(\rho,G)$, $n=\gcd(\rho/c,c)$ and $D=c/n$. Write $w=M/c$, $u=j/c$. The two gcd decompositions give $N=\rho/(cn)$ coprime to both $D$ and $G/c=\gcd(w,u)$. Cancel $cn$ from $\rho\mid X^2$ to get $N\mid D(w+u)^2$, hence $N\mid(w+u)^2$ and $\gcd(N,w)=1$. Take $L=\gcd(N,w+u)$ and $A=N/L$. Then $A\mid L$, and cancelling $c$ from the mark supplies $v=(u+nN)/s$. This construction works for repeated prime powers.

## Moving a divisor

Suppose only $\rho\mid(M+j)^2$ and $j<k\le M$. The starting row can fail. By `transfer_iff`, for any $\sigma\mid\rho$ the exact new test at $k$ is
$$
\sigma\mid(k-j)^2,\qquad 4k-1\mid4\sigma+1.
$$
Indeed the first constraint is equivalent to $\sigma\mid(M+k)^2$ by the gcd of squares, and the second is the mark after multiplying by four. By `descend_of_factor`, if $(k-j)^2<p$, the resulting target divides $T_M(\rho)$ and is strictly below $p$. For a prescribed factor one can generate candidate labels from divisors of $4\sigma+1$ before consulting another row.

Three restrictions matter.

* A successful transfer has $3k-1\le\sigma\le(k-j)^2$ by `Marked.borrow`. No adjacent step retains the whole new divisor from the old square.
* A gap dividing $M$ forces $T_M(\sigma)=1$. This is impossible by the negative Jacobi symbol in [Exchange](../ESC/Exchange.lean), as used in `no_transfer_of_dvd`.
* If the same $\rho$ is **marked** at both indices, `Marked.spacing` gives $(4j-1)(4k-1)\le 4(k-j)^2+1$. In particular $k>5j$ when $j\ge2$. Indeed $g=\gcd(4j-1,4k-1)$ is coprime to $4\rho$ and divides $k-j$. Thus $g^2\rho\mid(k-j)^2$. The lcm divides $4\rho+1$, so the label product is at most $g(4\rho+1)\le 4g^2\rho+1$.

## A strict drop at 541

At $M=135$, $j=19$, $X=154$, the divisor $2156$ is marked and its minimum is $2156>541$. Drop a factor of $22$ to get $\sigma=98$. Use $k=33$ since $4\sigma+1=3\cdot131$, $131=4k-1$ and $(k-j)^2=196$. The new minimum is $98$. Theorem `descent_541` certifies both routes and the obstruction for the old divisor. A separate elementary check gives uniqueness at the old label. Among $2^a7^b11^c$, $0\le a,b,c\le2$, only $2^2 7^2 11$ equals $56$ modulo $75$. This uniqueness check is outside the Lean statement.

**Open step.** A uniform procedure would need to supply a factor with both gap divisibility and the prescribed modulus. The rule above allows an unmarked starting divisor but does not guarantee any such factor. For a close move, one must generally allow new prime factors outside the old square. The lower bound on the gap does not apply if only part of the new divisor came from that square.

## Primary comparisons

The targeted refresh checked [Dahan's reconstruction](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3178-L3205), [withdrawn Type I and II comparison](https://arxiv.org/abs/2609.09204v2), [the December 8 exceptional set revision](https://arxiv.org/abs/2611.14167v2), [Adeel's Lean repository](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [the formal-papers solution types](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/Diophantine/ErdosStraus/SolutionTypes.lean), [Pasky's archive](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [the swarm project](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) and [a solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). These are comparisons for parameterizations and search scope. No outside proof claim or code enters the module.
