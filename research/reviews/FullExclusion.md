# Independent review of the extra positive relations

**Pass, with an exact restriction on the useful range.** I compiled [FullExclusion.lean](../../ESC/FullExclusion.lean) at SHA-256 prefix `230a16f5d760` against [the note](../FullExclusion.md) at `2363c3e232ee`. All five public theorems and the private helper use only `propext`, `Classical.choice` and `Quot.sound`. The finite reduction and limitation below are on paper.

## Checked scope

The positive orientation of a dual factor has character one directly. The negative orientation is impossible under the full Type II exclusion by **GlobalII.rescue**. The statement **first** gives membership in Dual. Combining it with the exclusion rules out each prime $3\bmod4$ in $p+4$. Choosing just one Gaussian prime above each split prime, with the full required exponent, gives a primitive sum of two squares. The one-cell identity in **bridge** does not assert a supply of either the dual factor or the cell.

In the reflected row the transfer works by $pr\equiv1\bmod4a$ for each divisor $a$. Multiplicativity forces both symbols to be equal and nonzero, and $r\equiv1\bmod4$ handles the negative orientation. The same transfer for $p-r=4K>0$ uses $p\equiv r\bmod4a$. At the proposed partner with $4dNb=pr-1$, the plus sign $b\equiv N$ requires $r\mid4dN^2+1$ and the minus sign requires $r\mid4dN^2-1$, since $4dN$ is invertible. At 8761 I verified $pr=919905$, $K=229976$, and the two divisor products have Euler signs $+1,-1$ respectively, with combined product $883728=17\cdot228^2$. The [separator](../NeutralSpan.md) assigns $8\cdot323$ sign $-1$ although its true sign is positive.

## Why an unrestricted span automatically gains every positive class

Work at a Mordell prime and take the prime exponent vectors modulo two. Every $z>1$ with $z\equiv1\bmod4p$ is already a **positive** dual factor. Set
$$
i=p,\qquad d=(z-1)/(4p).
$$
Then $p+4di^2=pz$ and $z=4di+1$. This works without any Type II hypothesis.

Now take any positive integer $n$ with $\chi(n)=1$. Its odd part still has positive sign. Multiply that odd part by 3 if necessary to obtain $q\equiv1\bmod4$. Both 2 and 3 are squares at $p$, and their individual columns are available at the reflected row $r=1,K=M$, using pairs $(1,2),(1,3)$ since $6\mid M$. Choose an odd $Y$ with $qY^2\equiv1\bmod p$, possible by the sign of $q$. Then $z=qY^2\equiv1\bmod4p$, so the dual factor supplies precisely $\nu(q)$. The trivial $z=1$ gives the zero vector. Undoing the 2 and 3 corrections supplies $\nu(n)$. For example at 8761 one can take $q=3\cdot17\cdot19$, $Y=1905$, $z=3516525225$, $d=100346$.

Thus under the exclusion, adding all dual and reflected columns gives **exactly the kernel of the quadratic character** before any ordinary cells. A prescribed negative target $N$ is in the resulting enlarged span if and only if some ordinary cell $a,b$ has negative product. In that case apply the preceding construction to $n=Nab$. Conversely a sum of positive columns alone cannot give a negative target. This collapses the unrestricted version of the proposed search. The result concerns span membership and does not give the specific one-factor, one-cell identity demanded by **bridge** for every $N$.

## Cutting out precisely the trivial tail

For a positive dual orientation with $z>1$, write
$$
z=4dik+1,\qquad Fz=p+4di^2,\qquad B=kF-i.
$$
The two identities
$$
Bz=kp-i,\qquad 4diB=p-F
$$
give $B\ge0$ since $z>i$. If $B=0$ then $i=kp$ and $z\equiv1\bmod4p$. Otherwise $4di<p$. A direct bound is $k\le(p+4di^2-1)/(4di)$ from $z\le p+4di^2$. Also $B+i\le iB+1\le M+1<p$, ruling out $z\equiv1\bmod p$ by the first identity. Thus $B=0$ is exactly the tail above.

For a substantive construction, retain only the positive dual factors with $4di<p$ and enumerate the divisors on those forms. This is finite and loses no other nontrivial positive factor. Reflected reciprocal rows have a finite reduction too. Remove common factors of a nonidentical pair, writing $a<b$, $K=abd$ and $kr=b\pm a$. Then $2adkr\le4abd-2=pr-3$, and
$$
2adk<p,\qquad (4adk-p)b=\pm pa-k .
$$
The coefficient is nonzero and $k<pa$, so these bounded parameters determine at most one allowable sign and one $b$. This is the reflected counterpart of [AllColumns](../AllColumns.md).
