# Review of the complementary rank test

**Pass.** I checked the [paper argument](../ComponentsTensor.md) at SHA-256 prefix c057fe1d7ad2. The following refinements are also on paper.

## Sources and checks

I checked both pinned TeX sources at 0a7d702. The arithmetic rank proof expands a nonzero minor by rows, with an integral divisible error and a dyadic approximant, after a Frobenius-error estimate on an identity block. Here a principal minor is nonzero by a unique least-valuation permutation term. The adelic height lemma requires simultaneous decompositions at the indicated places, including infinity and those over 2, and a strict geometric loss. Neither is supplied by a graph of divisors. The cited family 382 scope file explicitly excludes the general results from its Comparator statements. The separate transfer README at dde3746 requires a uniform spectral estimate.

For the rank-one matrix there is also a direct proof. At $\ell^e\parallel v$ put $h=\lceil e/2\rceil$. Two failures at $\ell$ have combined valuation at most $2h-2$, too small for an edge. This is why the precision $2h-1$ works. If $f_\ell$ rows are colored by $\ell$, the missing pairs include all $\sum_\ell\binom{f_\ell}2$ same-color pairs, giving the displayed Cauchy bound. For $v=(ab)^2$, the sparse threshold of chromatic number greater than two already forces a triangle. Classify vertices by the subset of $\{a,b\}$ missing from $W$. Adjacency is disjointness. Empty sets are universal vertices. Removing them leaves a bipartite graph. If the whole graph has no triangle it either has no universal vertex, has one with an edgeless remainder, or consists just of two adjacent universal vertices.

I factored the two integers by successive trial division and iterated $p<4qW<2p$ independently. For $98641$ this gives precisely $W=1455,1524,2854$, with residues $9,0,28$ modulo 36 after squaring, and $0,6,12$ for the pair products. Euler's criterion first gives a negative sign at 17. Divisor 76 passes the fixed Type II test at index 2. For $21079081$ the sole eligible row for $q=73,v=27$ is $(107,72189)$, with $r=193009323$. These checks distinguish sufficiency from necessity.

## A free local condition from the sign

The graph has a stronger forcing threshold. Fix $1<v<p$ and $\chi(q)=-1$, where $\chi$ is the symbol at $p$. For **every** row satisfying $4q\mid p+s$ and $s\mid p^2+4qv$ one has
$$
\left(\frac{v}{s}\right)=1.
$$
Indeed $(p,s)=1$, $s\equiv3\bmod4$ and $(q/s)=(q/p)=-1$ by [sign transfer](../../ESC/Remaining.lean#L55-L69). Taking Jacobi symbols of $p^2\equiv-4qv\bmod s$ proves the identity. It holds even at a failed diagonal.

A successful diagonal requires $\chi(v)=1$. Write $v=b u^2$ with $b$ squarefree. If $v\mid W^2$, then $W=bu a$ for some $a$ and $r=b a^2$. Thus $4qb\mid p+s$, $s\mid4qb a^2+1$, so [typeI_sign](../../ESC/Remaining.lean#L71-L84) gives $\chi(qb)=-1$. Since $\chi(q)=-1$ and $u<p$, this gives the claim.

Now suppose $\chi(v)=1$ and $\ell=2$ or $3$ divides $v$ **exactly once**. Remove $\ell$ completely from the precision $m$ and the color list. If the diagonal passes at every other prime then $v/\ell\mid W^2$, so the squarefree part $B$ of $v/\ell$ divides $W$. By $4B\mid s+p$, sign transfer gives
$$
(B/s)=(B/p)=1
$$
because both 2 and 3 are residues at $p$. The first identity therefore gives $(\ell/s)=1$. For $\ell=2$ this means $s\equiv7\bmod8$. For $\ell=3$ it means $s\equiv-1\bmod3$ since $s\equiv3\bmod4$. As $p\equiv1\bmod24$ and $q\ge11$ is prime, either conclusion gives $\ell\mid W$. Hence some **retained** prime witnesses every diagonal failure. The clique and sparse arguments work with $m/\ell$ and $\omega(v)-1$ colors. When the latter is zero, any single row suffices.

In particular for $v=2,3$ the norm divisor in the original class modulo $4q$ already suffices. At $v=6$ either 2 or 3 may be removed, but removing both fails. With $p=204481$ prime, $q=11$, the norm is $41812479625$. The short rows $(s,W)=(119,4650),(1747,4687)$ have one success and one failure. Both meet the base congruence. The second $W$ is coprime to 6. Their product passes even the reduced threshold 2, which forces one success. These facts are verified by integer arithmetic.

## Complementary divisors give the same local data

Allow $s$ of any length and omit $v\le W$ if seeking a solution by either progression. Write $N=p^2+Av$, $A=4q$, $s'=N/s$. Then $s'\equiv-p\bmod A$ since $ss'\equiv p^2\bmod A$ and $s\equiv-p\bmod A$. With $W'=(p+s')/A$,
$$sW'=pW+v,\qquad \gcd(W',v)=\gcd(W,v).$$
Here $s$ is coprime to $v$ by the norm identity and $p\nmid v$. Hence the two representatives have identical truncated valuations at every prime of $v$. Pairing divisors alone cannot give an edge between two copies of a failed diagonal.

On success orient so $W\le W'$, set $r=W^2/v$, and take $t=(Ar+1)/s$, integral since $v(Ar+1)=s(W+W')$ and $(v,s)=1$. Then $vt=W+W'$ and $pt+1=AWW'/v$. Thus $st\le pt+2$, and $t\equiv3\bmod4$ gives $s\le p$. Since $p\nmid N$ this implies $s<p$. The prime label and $v$ are preserved without needing either size condition initially. Existence of even the relaxed rows in the quantities required at every residual prime remains open.
