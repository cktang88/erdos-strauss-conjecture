# A marked divisor has a unique index

[UniqueMark.lean](../ESC/UniqueMark.lean) strengthens the [spacing obstruction](Minimum.md) to impossibility. **Marked.unique** says that for fixed $M$ and $\rho$, if $\rho$ is marked at two positive indices then those indices coincide. The proof does not require $j,k\le M$, primality or GRH. All three public theorems use only the standard Lean axioms.

## The gap and the two congruences

Suppose $0<j<k$ and write $s=4j-1$, $t=4k-1$. By **Marked.product** and **shared_square** the two marks give
$$
s\mid4\rho+1,\qquad t\mid4\rho+1,\qquad \rho\mid(k-j)^2.
$$
The theorem **no_double_label** uses only these three conditions and the index inequalities. In particular $\rho>0$. Put $g=\gcd(s,t)$, $x=s/g$ and $y=t/g$. Then $\gcd(g,4\rho)=1$ and $g\mid k-j$ since $g\mid4(k-j)$. Thus
$$
\delta=(k-j)/g=(y-x)/4,\qquad
a=\delta^2/\rho,\qquad b=(4\rho+1)/(xy)
$$
are positive integers. Indeed $\rho\mid\delta^2$ by cancellation and $gxy=\operatorname{lcm}(s,t)\mid4\rho+1$. In particular $g\mid b$. Now $x\equiv y\bmod4$, $(y-x)^2=16a\rho$ and $xyb=4\rho+1$ imply
$$
x^2+y^2+4a=(2+4ab)xy.
$$

## Vieta descent

The theorem **root_class** proves that for any positive $a,b,x,y$ satisfying this equation, $x\le y$ and $x\equiv y\bmod4$, one must have $b=1$ and $x\equiv1\bmod4$. Use induction on $x$. The other root $z=(2+4ab)x-y$ is a positive integer since $yz=x^2+4a>0$. It satisfies $z\equiv x\bmod4$. If $z<x$ use induction at $(z,x)$, which satisfies the same equation. Otherwise
$$
0\le(y-x)(z-x)=4a(1-bx^2).
$$
Thus $b=x=1$. This proves the claim, including the case of coinciding roots.

Since $g\mid b$, we get $g=1$ and $s=x\equiv1\bmod4$, contradicting $s=4j-1$.

## Exact residue count on paper

For $\rho>0$, let $C=\prod_{\ell\mid\rho}\ell^{\lceil v_\ell(\rho)/2\rceil}$ over its prime divisors. List the positive divisors $s\equiv3\bmod4$ of $4\rho+1$. Each gives a progression of $M$ via $j=(s+1)/4$ and $M\equiv-j\bmod C$. This is exactly the unrestricted mark since $\rho\mid(M+j)^2$ is equivalent to $C\mid M+j$, and $s\mid4\rho+1$ is equivalent to $s\mid j+\rho$. These progressions are pairwise disjoint by **no_double_label**. Hence their combined density among $M$ is exactly the number of listed divisors divided by $C$, with only finitely many individual terms to remove for $j\le M$.

Disjointness at a fixed $\rho$ gives no disjointness between two different divisors. For a label change starting from a successful mark one must change the divisor too. A subfactor such as the one at 541 in [Minimum](Minimum.md) can work. A procedure guaranteeing such a subfactor remains open.
