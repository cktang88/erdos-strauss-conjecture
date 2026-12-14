# A ternary lattice of determinant equal to the input

[Mixed signs](MixedFrame.md) · [Exact integer replay](../scripts/lattice_basis.py)

**Paper result.** At $p=2521$, two positive definite integral ternary lattices of determinant $p$ are isometric over the reals and every $\mathbb Z_q$. One admits the required basis. The other admits no such basis, even allowing arbitrary auxiliary length and independent signs. At $3361$ no lattice with a vector of squared length one admits such a basis. These are obstructions to choosing a lattice, not to Erdős–Straus.

## A start from a binary form

Call a basis $t,u,w$ marked if it has Gram matrix
$$
T=\begin{pmatrix}
 L&b&1\\ b&s&0\\1&0&W
\end{pmatrix},
\qquad W=4aA,\qquad (2ab)^2\equiv1\bmod s
$$
with $a,A,L,s$ positive integers and $b$ integral. If $d=Ls-b^2>0$, then $\det T=Wd-s$. Thus determinant $p$ supplies the missing divisibility exactly. Changing $b$ to its absolute value is harmless. As in the mixed construction, the triple is $(Aad,Avd,pavd)$ with $v=(A+pa)/s$.

To start from $p$, take a positive binary form with Gram matrix
$$
C=\begin{pmatrix}d&-x\\-x&c\end{pmatrix},\qquad dc-x^2=p.
$$
For example choose $d$, a square root $x$ of $-p$ modulo $d$ and set $c=(p+x^2)/d$. Work in $\langle1\rangle\perp C$ with basis $f,z,r$ in that order. Take a positive $k$ coprime to $x$ and $kj-\ell x=1$. Use
$$
 t=jf+\ell z,\qquad u=xf+kz,\qquad w=kf+r.
$$
This is an integral basis. It has the required pairings with $w$, and
$$
s=x^2+dk^2,\quad W=c+k^2,\quad L=j^2+d\ell^2,\quad b=jx+d\ell k.
$$
For any split $W=4aA$, the remaining test is $s\mid4a^2d+1$. This is equivalent to the mixed signs since $d+b^2=Ls$. The binary input forces the linear row without building $p$ from a progression. The search still needs a compatible basis and split.

At $1201$, $(d,x,c,k,a,A)=(11,8,115,5,35,1)$ gives $s=339,L=124,b=205$. Here $2ab\equiv112\bmod339$, equal to $+1\bmod3$ and $-1\bmod113$. The triple is $(385,1364,57335740)$. At $2521$, $(47,8,55,1,7,2)$ gives $(658,14946,131876031)$.

## How to exclude every basis at fixed determinant

If $f=\alpha t+\beta u+\gamma w$ has squared length one in a marked lattice then
$$
1=\frac{p\alpha^2}{Ws}
 +\frac{(b\alpha+s\beta)^2}{s}
 +\frac{(\alpha+W\gamma)^2}{W}.
$$
For $s\ge3$ the coefficient $\alpha$ cannot vanish. Change sign to take $\alpha>0$. Set $B=\lfloor\sqrt{Ws/p}\rfloor$. If $2B<W$, then $\gamma=0$ because $\alpha\le B$ and $\sqrt W\le W/2$. Consequently
$$
s=d\alpha^2+(b\alpha+s\beta)^2.
$$
Also the orthogonal complement of $f$ represents $d$. Indeed the integral vector $(f\cdot u)t-(f\cdot t)u$ is perpendicular to $f$ and its squared norm is $d\|f\|^2=d$ by the two-dimensional Gram identity.

There is no assumed cutoff on $L$. Every such basis gives a solution with first denominator $X=Aad$. Take all denominators from the exhaustive [sorted triple list](../scripts/least_supplier.py), letting $s=4X-p$. Then $n=a^2d$ divides $X^2$ and $s\mid4n+1$. Try every such $n$, every $a$ with $a^2\mid n$ and $n\mid aX$, and take $d=n/a^2$, $A=aX/n$. The displayed test contains all possibilities, with some possible extras. At the two primes used here $s\ge3$, and the replay checks $2B<W$ for every case.

* For $2521$, the nine triples give twelve choices of $(s,a,A,d)$. The only possible $(d,\alpha,|b\alpha+s\beta|)$ are $(47,1,8),(11,5,14),(19,3,62),(11,27,74),(47,23,180)$.
* For $3361$ there is no possible row. Therefore every construction using an orthogonal unit summand fails at this prime even if the marked length $L$ is unbounded.

## Why local isometry alone cannot decide

At $2521$ compare the two lattices
$$
\langle1\rangle\perp\begin{pmatrix}47&-8\\-8&55\end{pmatrix},
\qquad
\langle1\rangle\perp\begin{pmatrix}22&3\\3&115\end{pmatrix}.
$$
The first has the explicit basis above. In the second, the complement of the distinguished unit vector represents none of $11,19,47$. Its form is $22(x+3y/22)^2+(2521/22)y^2$. A nonzero $y$ gives a value above 47, and $y=0$ gives a multiple of 22. The unit test therefore excludes every marked basis.

Both binary summands are positive definite of determinant $2521$. At odd primes away from $2521$, unimodular binary forms over $\mathbb Z_q$ with the same determinant are isometric. Indeed after diagonalization, every unit is represented modulo $q$ by intersecting two sets of size $(q+1)/2$, a nonzero partial derivative lifts the representation and the orthogonal second line is determined up to square. At $2521$ diagonalize using unit pivots 47 and 115. Their ratio is a square by Euler's criterion and Hensel lifting, and so is the ratio of the other diagonal entries. At 2 the two diagonalizations have unit square classes $(7,7)$ and $(3,3)$ modulo 8. The matrix with columns $(1,2),(-2,1)$ scales the identity by five and is invertible over $\mathbb Z_2$. This identifies the two forms since $5\cdot7\equiv3\bmod8$ and every unit $1\bmod8$ is a square. Thus even fixing the entire genus does not guarantee the right basis in a specified class.

## Source refresh

The December 13 Chicago search checked [binary quadratic form classes in Lean](https://github.com/karlesmarin/zagier-windmill-lean), [Legendre's ternary theorem in Lean](https://github.com/MichaelStollBayreuth/LegendreQF), [composition of binary forms](https://arxiv.org/abs/2311.17746v6), [conditional short-interval statistics for genera](https://arxiv.org/abs/2611.32160v1), [Egyptian fractions over norm-Euclidean rings](https://arxiv.org/abs/1405.4025v2), [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1), [Alpöge](https://alpo.ge/), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [Pasky](https://github.com/pasky/erdos-straus/commit/89752005d0c30e3515dbe4e49887d30711f3cc20) and [notebook listings](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). None of the abstract or metadata checks supplied the necessary integral marked basis. OpenAlex also returned a [divisor lattice claim](https://doi.org/10.5281/zenodo.18366839), a different use of the word lattice. No external claim enters this argument. Problem 242 returned 403, DuckDuckGo a bot challenge and Bing irrelevant results.
