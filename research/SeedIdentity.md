# A simultaneous resultant for the signed seed

Lean checks the construction for $v\mid bh^2$ in [SeedMatch.force](../ESC/SeedMatch.lean), including the example. See the [review of the two branches](reviews/SeedLean.md).

**Paper construction.** The two factors at 21079081 can be extracted independently from the primitive seed. There is a remaining matching condition on their sizes and cofactors. This gives a sufficient test and an obstruction to forcing it with two large factors. It does not establish uniform supply.

## Extract two divisors before forming the trial multiplier

Let $pn=U^2+5E^2$, $U>E>0$, $p$ prime, $p\equiv1\pmod{24}$. Choose positive $h,j,m$ and $v\in\{1,2,3\}$. Put
$$
t=vhj,\qquad B=vj^2,\qquad X=U-E,\qquad Y=3U-2E.
$$
Form two ordinary gcds
$$
G=\gcd(X,nt-6E^2),\qquad H=\gcd(Y,49mE^2+9Bn).
$$
Take $s\mid G$, $b\mid H$ with $0<s<p$, $\gcd(s,n)=\gcd(b,9mn)=1$. Then
$$
p\equiv t\pmod s,\qquad mp\equiv-B\pmod b.
$$
Indeed $pn-6E^2=X(U+E)$ and $9pn-49E^2=Y(3U+2E)$. These formulas also allow signed differences in the gcds.

Here is a sufficient **matching test** on the two outputs. Require
$$
ms=4b+B,\qquad (b/p)=-1,\qquad \gcd(b,4h)=1,
\qquad p\equiv1,\ s\equiv-1\pmod{4h^2}.
$$
Then $b\mid p+s$ by the second congruence and cancellation of $m$. This gives the whole row modulus $4bh^2$. Set $q=bh^2$. The first congruence gives
$$
p^2+4qv\equiv t^2+4bh^2 v=vh^2(B+4b)=vh^2ms\equiv0\pmod s.
$$
This proves the row and norm tests together, without assuming a divisor of $p^2+4qv$. The sign is negative and [NormReroute.single](../ESC/NormReroute.lean) applies for $v=2,3$. For $v=1$ use `reroute` directly. The initial multiplier need not divide $Y$.

**Automatic sign.** For $v\mid h$ one may drop the sign test and replace the two small congruences by $4h^2\mid p+s$. Indeed $p\equiv vhj\pmod s$ and $s<p$ imply $v,j$ are units modulo $s$. From $4b\equiv-vj^2\pmod s$ we obtain $(b/s)=-(v/s)$ since $s\equiv3\pmod4$. For $v=2$ the new divisibility gives $s\equiv7\pmod8$, and for $v=3$ it gives $s\equiv-1\pmod{12}$. Thus $(v/s)=1$ in each case, also trivially for $v=1$. Since $4b\mid p+s$, [Row.transfer](../ESC/SharedLabel.lean) gives $(b/p)=(b/s)=-1$. In particular one need not preselect the signs of divisors of $H$ in this branch.

## Control and limit

For $p=21079081$, $E=31$, $U=9475737$, $n=4259654$, take $h=v=3$, $j=9$, $m=5$. Thus $t=81,B=243$. The gcd inputs give
$$
G=\gcd(9475706,345026208)=214,\qquad
H=\gcd(28427149,9316098743)=73.
$$
Take the odd part of $G$ and all of $H$. Then $5\cdot107=4\cdot73+243$, $p\equiv1$, $107\equiv-1\pmod{36}$ and $73$ is a nonresidue. This derives $q=657$ before checking the original norm. The parameters were recovered from the known control. The test explains this example and makes no prediction about the frequency of matches.

The relation between the two signed slopes gives a size obstruction independent of $p$'s factorization. Write $X=As$, $Y=Cb$. Since $Y=3X+E$, any match satisfies
$$
(mC-12A)s=BC+4E,\qquad (mC-12A)b=3AB+mE.
$$
In particular $mC-12A$ is a **positive integer**. Hence $b(s-4E)\le BY$ and $s(b-mE)\le3BX$. If $s>8E$ and $b>2mE$ then $bs\le6BX$. Thus with bounded $B,m$ and a small seed $E$ the two large divisors cannot have a product of order $U^{1+\varepsilon}$. Also $mC-12A$ must divide $BC+4E$ before one attempts to match $s$. A promising next step is to vary the slopes so the corresponding cofactor difference is small and positive. The two gcds alone give no such control.

## Source check

December 13, 2026. I checked [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952), [the exceptional-set paper](https://arxiv.org/abs/2611.14167v2) and live GitHub histories including [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/b973c1cc9d52ce1c9ff6eb5a39d4a5f95d4ea442), [Quarter Barrier](https://github.com/planicrand/erdos-straus-depth-lean/commit/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8) and [the notebook solver](https://github.com/Tne-max/erdos-straus-solver/commit/8184c788e52f606e793a742729b0d5e74fca3420). The retrieved updates did not supply this simultaneous identity. OpenAlex and the arXiv API were rate limited. No external theorem enters the construction.
