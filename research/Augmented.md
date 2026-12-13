# When a proposed extra column cannot help at any offset

[Augmented proposal](NeutralSpan.md) · [Primitive parameterization](AllColumns.md) · [Private primes](reviews/ProjectivePrune.md)

**Diagnosis.** I found no counterexample to the full augmented span rule. The following paper result rules out relying on the primality of one of the proposed shifts. For a large prime shift its coordinate occurs nowhere in the original array, including at arbitrarily large reciprocal offsets. The argument also applies to certain composite shifts. This gives an exact deletion rule before searching for a certificate. It does not show that the remaining columns generate the least nonresidue.

## An all-offset obstruction

Take a Mordell prime $p$, its least positive quadratic nonresidue $N$, and any $1\le j<N$. Write
$$
r=4j,\qquad p+r=\ell q,\qquad q\text{ prime},\qquad q>2(r\ell)^3.
$$
In particular $\ell$ is odd. Consider primitive projected pairs $a<b$ as in [AllColumns](AllColumns.md), even allowing both orientations on both row types.

* A direct equal pair never has $q\mid ab$. A direct opposite pair using $q$ requires a prime factor $3\bmod4$ in $\ell$.
* A reciprocal pair with $q\mid ab$ and opposite orientation requires a prime factor $3\bmod4$ in $\ell$.
* A reciprocal pair with $q\mid ab$ and equal orientation requires $\ell^2>r$.

Consequently, if $\ell^2\le r$ and no prime $3\bmod4$ divides $\ell$, the extra class $\nu(p+r)$ can be deleted. This includes **every prime shift** $p+4j>2(4j)^3$. Indeed $q>N$ follows from $p<q^2$ and $N^2<p$. For the latter write $p=uN+v$ with $0<v<N$. Since $v$ and $-1$ are residues, $u$ is a nonresidue and $u\ge N$. Now $q$ occurs exactly once in this product, in no other added product because $q>N$ and $0<|j-j'|<N$, and in neither the free primes nor the target. Cancellation of the gcd of an original pair changes its product by a square, so unreduced pairs cannot rescue the coordinate. Even when the numerical criterion fails the new columns have disjoint support above the free primes, by the same difference argument.

In particular **all prime additions can be dropped simultaneously for every sufficiently large Mordell prime**. The [Burgess bound in McGown's explicit form](https://arxiv.org/abs/1011.4490v1) gives $N-1=O(p^{1/4}\log p)$, applied to the initial run of ones of the nonprincipal quadratic character. Thus $2(4j)^3=o(p)$ uniformly for $j<N$. This asymptotic corollary uses the cited theorem. The individual test is elementary.

## Proof

Write $K=abd$. In a direct row $2abd<p<q\ell$. If $q\mid a$ then $b>a\ge q$, impossible. If $b=qz$, then $2adz<\ell$, and
$$
t=(4adz-\ell)q+r .
$$
The coefficient is odd and positive since $t>0$ and $q>r$. Thus $t>q$. Write $kt=b\pm a$. Then $k<2z<\ell$ and $kr\equiv\pm a\bmod q$. As $kr+a<q$, this requires $kr=a$, with the plus sign. But then $k(4adz-\ell)=z$ and $a=kr$. Coprimality gives $\gcd(a,k)=1$, so $k=1$ and $a=r$. In the plus case $b+a=t$ forces $4adz-\ell=z$, or $\ell=(4r d-1)z$.

Thus only a direct opposite pair is possible and $4rd-1\equiv3\bmod4$ forces a prime $3\bmod4$ dividing $\ell$. This orientation is discarded in the proposed rule.

In a reciprocal row write $kt=b+\sigma a$, where $\sigma=+1$ for opposite and $-1$ for equal. By [the checked bounds](../ESC/AllColumns.lean),
$$
2adk<p,\qquad e=4adk-p,\qquad eb=k+\sigma pa,\qquad \operatorname{sign}(e)=\sigma .
$$

If $a=qx$ then $2xdk<\ell$. Put $h=4xdk-\ell$, odd with $|h|<\ell$. Since $e=hq+r$, multiplying the equation for $eb$ by $h^2$ and reducing modulo $e$ gives
$$
e\mid k(h^2+4\sigma d r^2x^2).
$$
The right side is nonzero by parity. Its magnitude is less than $\ell^3+r^2\ell^2$, since $2xdk<\ell$. This contradicts $|e|\ge q-r$.

It remains to treat $b=qz$. We have $k\equiv\sigma r a\bmod q$. First $k<q/2$. Otherwise $ad<\ell$ and $|e|\le(k+pa)/q<2\ell^2$. Writing $k=uq+\sigma r a$ gives
$$
e=(4adu-\ell)q+r(1+4\sigma da^2).
$$
The coefficient of $q$ is odd, forcing $q<2\ell^2+r(1+4\ell^2)$, impossible.

Set $w=(ra-\sigma k)/q$, a nonnegative integer since $k<q/2$. If $w=0$, then $\sigma=+1$ and $k=ra$. Coprimality of $a,b$ implies $\gcd(a,k)=1$, so $a=1$ and $k=r$. Now $ez=\ell$ and $e>0$ is 3 modulo 4, proving the required restriction.

Suppose $w>0$. From $ra>q/2$ we get $dk<r\ell$. Also $dkw=dk(ra-\sigma k)/q<r\ell/2+dk/2<r\ell$. Substitution for $a$ gives
$$
(Hq+A)z=\sigma\ell w q+B,
\quad H=4dkw-r\ell,\quad A=r^2+4\sigma d k^2,\quad B=\ell k-\sigma r w .
$$
Hence $Hq+A=re$ divides
$$
H B-\sigma\ell w A=-rk(\ell^2+4\sigma d w^2)\ne0 .
$$
The determinant has magnitude below $r^2\ell^3+4r^3\ell^2$, and $|A|<5(r\ell)^2$. If $H\ne0$, then $|H|\ge4$ and $4q<r^2\ell^3+4r^3\ell^2+5(r\ell)^2<8(r\ell)^3$, impossible.

Thus $H=0$. Now $4adk=q\ell+\sigma f$ with $f=\ell k/w$ a positive integer, so $e=r+\sigma f$. Reduce $k/w=k'/w'$ to lowest terms. We have $w'\mid\ell$, $k'\mid f$ and $k'\mid q\ell$. Since $k'<q$, primality implies $k'\mid\ell$. Therefore $\ell=h k'w'$ and $f=h(k')^2\le\ell^2$ for a positive integer $h$. For $\sigma=-1$ negativity of $e$ gives $\ell^2\ge f>r$. For $\sigma=+1$, $f\equiv e\equiv3\bmod4$ gives a prime factor 3 modulo 4 in $h\mid\ell$, as required.

## Refocus

A streaming binary elimination search with the whole shifts gave no failure that could be certified by the complete generator. This is exploratory evidence only. A certificate using the shifts needs every prime with odd valuation at or above $N$, apart from $N$ itself, to be represented again by actual cells. Test this support condition before elimination. To force the new relations, concentrate on shifts with several linked factors and determine which factors must occur on the same primitive comparison. The all-offset obstruction shows why a prime-value conjecture for the shifts alone would not deliver this step.

The December 13 refresh included [least-nonresidue work](https://arxiv.org/abs/2405.13159v2), [square products of factorials](https://arxiv.org/abs/2610.01899v1), [Trybushnyi](https://arxiv.org/abs/2611.14167v2), [Pasky's AI notes](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/STATUS.md), [Adeel's Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/91ef9392639e68c097af2cf242dca29322aa7443), [the swarm archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [the solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420), and [OpenAI's release history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md). No external formal result is used here.
