# A diagonal merge requires a quadratic extension

**Paper theorem.** Let $p$ be an odd prime. No positive solution
$$
\frac4p=\frac1x+\frac1y+\frac1z
$$
with integral denominators admits a positive rational split $1/z=1/u+1/v$ with $uv=xy$. Thus an outer product of two positive rational two-vectors cannot shorten to a solution by merging opposite corners. The matrix of reciprocals
$$
\begin{pmatrix}1/x&1/u\\1/v&1/y\end{pmatrix}
$$
would have rank one. [A column merge](Rectangle.md) has a different outcome and can realize every solution at the primes treated there.

## Proof

Suppose the split exists. Then
$$
4xy=p(x+y+u+v),\qquad uv=xy=z(u+v).
$$
Hence $pu,pv$ are rational roots of the same monic integral quadratic $T^2-(4xy-p(x+y))T+p^2xy$, so they are integers.

If $p\nmid z$, then $u+v=xy/z$ is integral since its denominator divides both $p$ and $z$. Thus $u,v$ are integers too. Now $p\mid xy$, so $p\mid u+v$ and $p\mid uv$, giving $p\mid u,v$. Consequently $p^2\mid xy$ and $p\mid x+y$, so $p\mid x,y$. Each of the four terms is at most $1/p$. Equality forces $x=y=u=v=p$, giving $z=p/2$, impossible.

Let $z=pZ$. Factor the rank-one integer matrix of scaled denominators as
$$
\begin{pmatrix}px&pu\\pv&py\end{pmatrix}
=G\begin{pmatrix}ac&ad\\bc&bd\end{pmatrix},
\quad \gcd(a,b)=\gcd(c,d)=1.
$$
Take $c:d=x:u$ reduced. Both rows are integral multiples of $(c,d)$, and $G$ is the gcd of these multipliers. The two equations become
$$
4Gabcd=p^2(a+b)(c+d),\qquad 4Z(ad+bc)=(a+b)(c+d).
$$
Write $m=4Z-1\ge3$. Then $ac+bd=m(ad+bc)$ gives $(a-b)(c-d)>0$. Reverse both pairs if needed to have $a>b$ and $c>d$. The prime $p$ cannot divide both $a,c$, because $p\mid Gbd$ would then force $p\mid G$ whereas the right side of the first equation has valuation two. Transposing allows $p\nmid c$.

It follows that $c\mid a+b$. Meanwhile
$$
a(c-md)=b(mc-d),\qquad c-md=bh,\qquad mc-d=ah
$$
for a positive integer $h$, by coprimality. Adding gives $c\mid(m+1)(c-d)$, hence $c\mid m+1$. Since $c>md$, necessarily $d=1$ and $c=m+1$. This forces $b=h=1$ and $a=m(m+1)-1$. Both $m$ and $a$ are odd. Cancelling $c=m+1$ in the first equation yields
$$
4Ga=p^2m(m+2),
$$
contradicting parity.

## What survives over the reals

For any solution with $z<p/2$ one has
$$
2/\sqrt{xy}\le 1/x+1/y=4/p-1/z<1/z.
$$
Thus $D=xy(xy-4z^2)>0$ and the opposite corners have denominators $(xy\pm\sqrt D)/(2z)$. The theorem says $D$ is never a square. The **scaled** denominators are totally positive conjugate quadratic integers with norm $p^2xy$. For primes $p\equiv1\bmod4$ take $z$ least, using [the smallest denominator bound](Completion.md). At composite input $9$ the triple $(4,36,6)$ splits with $u=v=12$.

**A constraint on any choice of field.** Under the full Type II exclusion, with $z<p/2$, exactly one of $x,y$ is divisible by $p$, say $x$. Then $4xyz=p(xy+xz+yz)$ implies $v_p(x)=1$, since $p\nmid yz$. Hence $v_p(D)=1$. The quadratic field $\mathbb Q(\sqrt{D})$ ramifies at $p$. No fixed number field can supply such splits at infinitely many distinct input primes, since a prime ramifying in a subfield also ramifies in the larger field and only finitely many primes divide its discriminant.

## The field cannot be the obvious one

Suppose $p\equiv1\bmod8$ and $x$ is the sole multiple of $p$. The split field differs from $\mathbb Q(\sqrt p)$ for **every** such triple, even if $z$ is not least. In this generality $D$ may be negative. We mean the algebraic splitting field.

Write $x=pX$, $y=hb$, $z=ha$ with $(a,b)=1$. The equation
$$
4Xhab=pX(a+b)+hab
$$
forces $ab\mid X$, since $p\nmid ab$ and $(a+b,ab)=1$. Writing $X=dab$ then gives $d\mid h$. In the rest of this section reuse $u$ as an integer parameter. Put $h=du$, so
$$
4duab=p(a+b)+u,\qquad t=4z-p,\qquad tb=pa+u.
$$
Thus $ty-pz=du^2$, giving $du^2\equiv-4z^2\bmod t$. As $t\equiv3\bmod4$ and $(t,z)=1$, the Jacobi symbol $(d/t)$ is $-1$. It equals $(d/p)$ by quadratic reciprocity, because $p\equiv-t\bmod d$, $p\equiv1\bmod8$ and $t\equiv3$ or $7\bmod8$ with $t\equiv7\bmod8$ when $2\mid d$. Reducing the first equation modulo $p$ gives $4dab\equiv1$, so $(ab/p)=-1$.

The discriminant has the factorization
$$
D=p(d^2uab)^2 H,\qquad H=pb^2-4ua .
$$
At every odd prime dividing $a$, $H\equiv pb^2$ modulo that prime. At every odd prime dividing $b$, $H\equiv4pa^2$ by $tb=pa+u$. Consequently
$$
\left(\frac H{(ab)_{\rm odd}}\right)=\left(\frac{ab}p\right)=-1,
$$
where $(ab)_{\rm odd}$ denotes the odd part of $ab$. In particular $H$ cannot be a square, proving the field claim. Some odd prime dividing $ab$ is inert in $\mathbb Q(\sqrt p)$ and splits in the actual field. At $p=5$ the restriction on $p$ matters. The triple $(x,y,z)=(20,4,2)$ gives $D=5\cdot32^2$.

Any continuation through a diagonal merge has to construct the quadratic pair independently. Adjoining its discriminant after finding $x,y,z$ does not force shortening.

## Source check

December 13 evening, Chicago. [OpenAI's December releases](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), [Alpöge](https://alpo.ge/), [Pasky's z107 status](https://github.com/pasky/erdos-straus/blob/89752005d0c30e3515dbe4e49887d30711f3cc20/STATUS.md), [Adeel's Lean work](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [the Collatz project](https://github.com/cktang88/collatz/commit/817699dd21a173663473693d1a7d133b2dabaa85), [Lean projects](https://github.com/search?q=erdos-straus+language%3ALean&type=repositories), [AI projects](https://github.com/search?q=erdos-straus+AI&type=repositories), [notebooks](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories), [arXiv revisions](https://arxiv.org/abs/2611.14167v2), [practical numbers](https://arxiv.org/abs/2612.01830v1) and [star-shaped matrices](https://arxiv.org/abs/2605.23011v1) were among the sources and searches checked. Problem 242 returned 403 and OpenAlex 429. The rational obstruction is elementary. The field observation uses classical ramification and discriminant facts. Neither uses the announcement claims.
