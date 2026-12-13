# Nested positive divisors missing at every offset

## One fixed input on the long offsets

Let $p$ be a Mordell prime and $y>0$ coprime to $p$. Take any $t=4yj-p>p$, $K=yj$ and $z\mid K$. If $tk=4yz+\sigma$ with $\sigma=\pm1$, then
$$
0<tk\le y(p+t)+1<2yt,\qquad pk\equiv-\sigma\pmod{4y}.
$$
Here $t-p\ge2$. Thus $0<k<2y$ and the two possible residues of $k$ for the two signs sum to $4y$. At most one sign can occur over **all** these offsets, with a single value of $k$ determined by $p,y$. On rows coprime to $p$, multiplying $x+py$ by $z=K/x$ shows that the plus sign detects a quotient with input $y$. On a negative row with positive-character $y$, the minus sign tests for the inverse of $2y$ in [the signed set](NegativeOffset.md). Eliminating the minus sign still leaves the problem of producing the plus sign.

## A family missing both signs

For each $m\ge1$ there are infinitely many Mordell primes with a chain $y_0,\ldots,y_{m-1}$ of positive-character divisors, $y_i=529y_{i+1}$. At **every** positive offset $t=4y_i j-p$, neither $t\mid 4y_i z+1$ nor $t\mid 4y_i z-1$ holds for any $z\mid K=y_i j$, even without sign restrictions. On negative rows, $t$ is coprime to $K$. There the plus test is equivalent to a quotient with this input by taking $x=K/z$ and using $p\equiv4K\pmod t$. The minus test detects the inverse input. Indeed sign transfer gives $\chi(z)=-1$ in the plus case, so $\chi(x)=1$, and $\chi(z)=1$ in the minus case. Moreover **every negative row containing the entire chain** misses the full product target. Other divisors remain available, and failure of QuickII elsewhere is not asserted.

Put $r_i=311\cdot23^{2i}$. By CRT and Dirichlet take arbitrarily large primes
$$p\equiv1\pmod{840},\quad p\equiv2\pmod{11},\quad 11p\equiv-1\pmod{r_{m-1}},\quad 11p+1>72r_{m-1}^2.$$
All progressions are reduced. Put $y_i=(11p+1)/r_i$. Then $(y_i/p)=(311/p)=(-11/311)=(311/11)=1$ by reciprocity, and 11 is the least nonresidue since $(2/11)=-1$.

The common rows have $K=y_0 j_0$. For a negative row $j_0\ge11$ and $t\ge44y_0-p=(173p+44)/311$. Equality gives a short negative row. Taking $j_0=11h^2$ with $p\nmid h$ gives infinitely many more. Always $t>K+1$. A product hit would give $u,v\mid K$ with $t\mid u+v$. For $t>2K$ this is impossible. Otherwise $u+v=t>K$, so one summand is $K$, and the other $v=t-K>1$ divides both $K$ and $p=3K-v$, impossible since $K<p$.

Write $r=r_i,y=y_i$, so $y>72r$. For any $j>0$ with $t=4yj-p>0$, put $D=44j-r$. Then $11t=Dy+1$, hence $D>0$ since $r$ is odd. Suppose $tk=4yz+\sigma$ with $\sigma=\pm1$ and $x=K/z$ integral. The congruence $p(y+11)+1=y(p+r)\equiv0\pmod{4y}$ forces $k=Ly+11\sigma$ with $L>0$ and $L\equiv\sigma\pmod4$. Expanding $x(tk-\sigma)=4y^2 j$ gives
$$\big((xL-1)D-r\big)y+x(L+11\sigma D)=0.$$

If $xL=1$ then $x=L=\sigma=1$ and $ry=1+11D$, so $D=p$. This contradicts $11\nmid p+r$. Otherwise $xL\ge2$. If $xLD\ge4r$, the coefficient of $y$ is at least $xLD/4$, while $|x(L+11\sigma D)|\le12xLD$, forcing $y\le48$. If $xLD<4r$, the second term has magnitude below $48r<y$. Both terms must therefore vanish. This requires $\sigma=-1$, $L=11D$, $xD^2=4j$, and $r=44j-D$. Since $D$ is odd, $D^2\mid j$. Hence $r/D\equiv-1\pmod{11}$, impossible because every divisor of $r$ is 1 or 3 modulo 11.

For example $m=2$ permits $p=184087607761$, $y_0=6511137252$, $t=102402431327$ at $j_0=11$. A separate control $p=184147954201$ works for $m=1$ and misses all positive offsets below 47. For each $t=3,7,\ldots,43$ enumerate the divisor residues of $p(p+t)/4$ and check disjointness from their negatives. At 47 that intersection is nonempty.

December 13, 19:20 UTC. [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) still led the arXiv revision search. [Adeel's update](https://github.com/Adeel-19U/erdos-straus-lean/commit/60029e42c19e11d5cec2a2b1011456d90c461233) concerns Erdős 7. [Pasky](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a), [AI catalogue](https://github.com/RakTikoo/erdos-straus-certified-results), [notebooks](https://github.com/Tne-max/erdos-straus-solver/commit/8184c788e52f606e793a742729b0d5e74fca3420) and [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) supplied no new verified pointwise input. OpenAlex returned 429 and the problem page 403.

[Reproduce the numerical obstruction](../scripts/quotient_checks.py).
