# Referee check of the common square row

**Pass.** I replayed [SquareRow.lean](../../ESC/SquareRow.lean) at SHA-256 prefix `8999333977c7`. All six public theorems use only `propext`, `Classical.choice` and `Quot.sound`. The observations below are on paper.

## Quantifiers and signs

In the fixed construction, $W=uvd$, $r=v^2d$ and $s<p$. The identity $4q^2r+p+s=4qvd(u+qv)$ uses exactly the ordered factor of [Negative](../../ESC/Negative.lean). In the reciprocal construction $u+qv=mk$, so $W=vdk$, $r=v^2d$ and $s=4qW-p$ satisfy $sm=4q^2r+1$. This new label is positive but the short bound at the old label does not carry over. Conversely $p+s=4qW$ at $p=4M+1$ forces $s=4j-1$, $j>0$, $X=M+j=qW$. The fixed branch uses $j\le M$. The reflected branch uses [ResidualMark.decode](../../ESC/ResidualMark.lean) for arbitrary $j>0$.

For either branch, $J(q,p)=-1$ excludes $q\mid M$ by reduction modulo $4q$, so **every copy** of $q$ in $\rho=q^2r$ survives removing $\gcd(\rho,M^2)$. For a long label the resulting quotient is still defined, but [Minimum](../../ESC/Minimum.lean) proves attainment only at a short label.

One can sharpen the common search on paper. Write $J$ for the Jacobi symbol. Since $r\mid W^2$, split $r$ into two divisors of $W$ and apply the modulus flip to each. Thus $J(r,p)=J(r,s)$, even for long $s$. The reflected congruence forces $J(r,p)=-1$ by $4q^2r\equiv-1\pmod s$. The fixed congruence gives $s\mid qr+W$ after cancellation of $4q$, and hence $J(r,p)=J(W,p)$ since $J(q,s)=J(-1,s)=-1$. In particular $J(W,p)=1$ separates the two possible targets by sign. A blanket negative requirement on $r$ would lose actual fixed witnesses. At $p=2521$, $(q,W,s,r)=(53,12,23,18)$ passes the fixed test and $J(18,2521)=1$.

## A finite bound for the reflected side

From the reflected mark write $\rho=a^2d$, $X=uad$, $sm=4a^2d+1$, $pm+1=4dav$ and $a+v=um$ as in the decoder. All factors are positive. Swapping $a$ and $v$ gives $s'=4uvd-p$ with $s'm=4v^2d+1$, so $s'>0$ and $s'\equiv3\pmod4$. If $s\ge p$ then $a\ge v$, and equality is impossible since $m\mid2a$, $m\equiv3\pmod4$ and $\gcd(m,a)=1$. Hence $p-s'=(4vd(a-v)-2)/m>0$. Also
$$
ss'=p^2+4u^2d,\qquad 4uvd=p+s'<2p.
$$
Consequently $4u^2d<p^2$ and **$3s<2p^2$** for a long reflected mark. This bounds every reflected search on these primes, with no implication that a mark exists.

Swapping to the short side can lose the square of the selected negative prime. At $p=2521$ take $(q,W,s,r)=(47,1484,276471,2597)$. Here $J(47,p)=-1$, $q^2r=5736773$, $sm=4q^2r+1$ with $m=83$, and $(a,v,u,d)=(329,3,4,53)$. The swap gives $s'=23$ and $v^2d=477=3^2\cdot53$, whose only squared prime is positive in character. This falsifies automatic preservation of the square condition under shortening. It says nothing against a different short witness for the same prime.
