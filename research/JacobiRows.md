# Moving the inverse modulus while keeping both residues

For a prime $p\equiv1\pmod4$, take **any** row of [Inverse.Data](../ESC/Inverse.lean) with $0<2g<p$. Thus $r,t\in[1,4g)$, $4g\mid p+r$ and $rt=4gc+1$. Both residues are 3 modulo 4, so $c>0$. Write $J$ for the Jacobi symbol. Then

$$
J(gc,r)=-1,\qquad J(g,r)=J(g,p),\qquad J(c,r)=-J(g,p).
$$

Indeed $4gc\equiv-1\pmod r$ and $4$ is a square unit. The second equality follows by reciprocity from $4g\mid p+r$, as in [sign_flip_modulus](../ESC/Remaining.lean). These facts apply before finding any hit.

## A direct hit at a different modulus

Define
$$
X=(p+r)/4=gu,\quad N=(rt-1)/4=gc,\quad
w=\gcd(c,u),\quad G=gw=\gcd(N,X),\quad C=c/w.
$$
The row at $G$ has the same $r,t$ and quotient $C$, with $\gcd(C,X/G)=1$. Indeed $G\ge g$ preserves both strict residue bounds, and $G\mid X,N$. If $u=1$ then $G=g$. Otherwise $p=4gu-r>4g$ gives $G\le X=(p+r)/4<p/2$. Any other eligible modulus preserving this ordered pair divides $G$.

Write $H(N)=\prod_{q^b\parallel N}q^{\lceil b/2\rceil}$, taking the product over primes. The following conditions are equivalent for a pair occurring at some eligible row.

1. Some eligible row with this same ordered pair has a direct hit.
2. $C\mid G$.
3. $N\mid X^2$, or equivalently $c\mid gu^2$.
4. $p\equiv-r\pmod{4H(N)}$.

A direct hit at $g'$ means $N\mid (g')^2$. Since $g'\mid G$, it suffices to test $G$. The remaining steps follow by taking prime valuations. This extends the [normalization of existing witnesses](Normalized.md) to a test starting at a miss. The last congruence is also sufficient for a solution without assuming an eligible row. Take $g=H(N)$ and $a=N/g$, so $a\mid g$, $4g\mid p+r$ and $rt=4ga+1$. The construction in `Inverse.produce` uses just these identities and positivity. Bounds on $r,t$ still matter for claiming a direct hit with this exact pair.

At $p=12721$, start from $g=126$, $r=383$, $t=479$, $c=364$, $u=26$. Both lift directions and direct divisibility fail there. Now $w=26$, $G=3276$, $C=14\mid3276$. In this example $H(N)=1092$.

## Why the Jacobi sign alone stalls

Every divisor of $w$ divides $X$, so its sign agrees at $r$ and $p$. Thus transferring $w$ changes $J(g,p)$ and $J(c,r)$ by the same factor $J(w,p)$. In particular when $J(g,p)=1$, the negative sign in $c$ can transfer completely to $G$ while a positive factor of $C$ still blocks divisibility.

Take **every prime** $p\equiv7561\pmod{600600}$. The class is reduced and Dirichlet gives infinitely many such primes. It lies in $1\bmod840$. The starting row is
$$
g=150,\quad r=239,\quad t=359,\quad c=143=11\cdot13,\quad N=21450.
$$
Both $r$ and $t$ are prime. Writing $p=7561+600600k$ gives $u=13+1001k$, hence $w=13$ for every $k$. In fact $J(150,p)=1$, $J(13,p)=-1$ and $J(11,p)=1$ by periodicity modulo $4\cdot150, 4\cdot13, 4\cdot11$, respectively. The same three signs hold at $r$. The maximal row now has
$$
G=1950,\qquad C=11,\qquad J(G,p)=-1,\qquad J(C,r)=J(C,p)=1.
$$
Even $22C<G$ and $\gcd(C,G)=1$. But $C\nmid G$, and a positive lift in either direction at **any** eligible modulus $g'$ preserving $r,t$ would require $g'\ge11a>11\min(r,t)>1950$. So moving the entire negative part fails for all these primes, even allowing both lifts and all modulus changes preserving this pair.

This rules out a descent based only on transferring the negative sign within a fixed pair. A universal argument must justify the choice of pair or move between pairs. No complete Type II failure is claimed for these primes. The argument is on paper.

## Source comparison

Checked December 12, 2026 UTC. [Dahan's factor reciprocity and Type I restriction](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3207-L3227) and [Pasky's Jacobi transfer](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md#L94-L105) give related sign constraints. [Newton](https://doi.org/10.5281/zenodo.23760689) studies nonresidue forcing across shifts. The fixed-pair test above is a local divisibility calculation and makes no priority claim.
