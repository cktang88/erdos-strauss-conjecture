# A pair of forced norms from two varying-sum tests

[Lean](../ESC/GapStrategy.lean) · [Square gap](DyadicSupport.md) · [Earlier cutoff at five](Five.md) · [Other quadratic ring](NormDescent.md)

## Strategy decision

Write $a+b=mu$ and $Z=\lfloor p/(4ua)\rfloor+\lfloor p/(4ub)\rfloor+1$. The signed strip displacement is
$$
D=(pm+1)/4-abZ,\qquad 4uD=pa+u-sb,\qquad s=4uaZ-p .
$$
Increasing $m$ by four takes $b$ to $b+4u$. If $Z$ falls by $j$ the displacement changes by $-s+a(b+4u)j$. Thus on each constant-floor piece one skips by an entire direct offset. Even a jump satisfying $j=1$ has no unit-step guarantee. Exact cancellation requires a divisor of $ap+u$ in class $-p$ modulo $4ua$. I would retire unsupplemented continuity arguments. Instead apply the **other** forbidden class $-1$ on two such forms at once.

## Checked joint restriction

Suppose $p$ is prime, $p\equiv289,529\bmod840$ and QuickII fails. Set
$$
A=(p+5)/6\equiv9\pmod{20},\quad B=(5p+1)/6=5A-4\equiv1\pmod{20},
\quad H=\{1,3,7,9\}\pmod{20}.
$$
For any divisor $q$ of either number outside $H$, **classify** forces both $q$ and its complement to be $17\bmod20$ for $A$, or both $11\bmod20$ for $B$. Indeed a divisor in class 19 or 13 would yield a Type II divisor in class 19 by using either itself or three times itself in the corresponding linear form. The remaining classes follow by multiplication modulo 20. Thus $3q$ for $A$ or $q$ for $B$ yields a Type I divisor in class $11=-p\bmod20$ (**force**).

Moreover **seven** shows that whichever number has a factor seven has **every** divisor in $H$, using only Type II exclusion. Otherwise dividing the exceptional factor or its complement by seven would violate the classification. Class 289 gives $7\mid A$, class 529 gives $7\mid B$. In a counterexample **coupled** therefore forces both numbers supported entirely in $H$. All five theorems use only standard Lean axioms. This includes no search cutoff on the linear divisors.

## A mixed character consequence on paper

Now assume both supports lie in $H$. There are representations
$$
p=r^2+5s^2,\qquad A=x^2+5y^2,\qquad B=z^2+5w^2.
$$
Indeed the primitive positive forms of discriminant $-20$ have just two reduced classes, $(1,0,5)$ and $(2,2,3)$, by $|b|\le a\le c$ and the usual tie rule. The primes in $H$ split by reciprocity, hence are represented by one of these forms. The second form takes odd values only $3\bmod4$, the first only $1\bmod4$. Composition therefore puts each of our three numbers in the principal class since each is $1\bmod4$. Equivalently multiply the represented factors, pairing the nonprincipal ones. Take nonnegative coordinates.

Put $\eta=r/s\bmod p$ so $\eta^2=-5$, and let $\chi$ be the quadratic character modulo $p$. Then
$$
\chi\big((ry+sx)(rw+sz)\big)=\chi(\eta)=\chi(r).
$$
To see this, first write $X=x-5y, Y=x+y$. Then $X^2+5Y^2=p+5$ and
$$
C=(1+\eta)(x+\eta y)/\eta=Y+X/\eta,\qquad
(1+C)^2=2(Y+1)C\pmod p.
$$
Every odd prime dividing $Y+1$ sees $p\equiv X^2$ and $0<Y+1<p$, so reciprocity and $\chi(2)=1$ give $\chi(Y+1)=1$. As $C$ times its conjugate is 1, the displayed identity yields $\chi(C)=1$.

Similarly $Z=z-5w,W=z+w$ obey $Z^2+5W^2=5p+1$. Negate both if necessary to make $Z\ge0$. The product $L=Z+\eta W=\pm(1+\eta)(z+\eta w)$ satisfies $(1+L)^2=2(Z+1)L$. Every odd prime other than 5 dividing $Z+1$ sees $p\equiv W^2$, and $\chi(5)=1$ here. Again $Z+1<p$, hence $\chi(L)=1$. Multiplying the two sign equations proves the result since $\chi(s)=1$ by $p\equiv r^2\bmod s$.

If $r$ is odd then $r\equiv\pm2\bmod5$, so $\chi(r)=(5/r)=-1$. Thus one of these two mixed coordinates is a prescribed negative class. By the norm identity
$$
(ry+sx)^2\le pA/5<p^2/16,\qquad (rw+sz)^2\le pB/5<p^2/4 .
$$
At class 529 we can even arrange **both** candidates below $p/4$ after removing one factor of 2 from the second. Indeed $7\mid B$. Since $7\mid z^2+5w^2$, choose the sign in
$$
(z'+w'\sqrt{-5})=(z+w\sqrt{-5})(2\pm3\sqrt{-5})/7
$$
to obtain integral coordinates. If $7\nmid w$ use $z/w\equiv\pm3\bmod7$ to choose the sign, and otherwise both coordinates are multiples of seven. The multiplier has norm one and swaps the coordinate parities. Take absolute values and use whichever representation has even $w$ since $s$ is even. These identities give candidate inputs to [the norm test](NormDivisor.md). They do not force its required divisor. The sign hypothesis on $r$ matters.

## Controls and scan

All three primes below miss the two class-19 tests and have a Type II hit elsewhere. The entries can be checked by trial division and [the two short tests](Remaining.md).

| $p$ | $A$ | $B$ | First Type II index |
|---:|---|---|---:|
| 670849 | $17\cdot6577$ | $3\cdot7^2\cdot3803$ | 10 |
| 20297209 | $3\cdot7\cdot41\cdot3929$ | $3271\cdot5171$ | 9 |
| 532249 | $43\cdot2063$ | $3\cdot7\cdot21121$ | 14 |

The first two realize the two exceptional alternatives. The last has $(r,s)=(302,297)$ and both signs positive at $(x,y)=(297,10),(z,w)=(664,23)$. Two additional controls show why the actual divisor still matters. At $p=4729$, take $(r,s,x,y,z,w)=(43,24,28,1,39,22)$. The candidates are $715,941$ with signs $-,+$. The negative prime 11 in 715 gives a norm hit at $u=12$ with divisor $23$. At $p=9769$, the tuple $(83,24,32,11,69,26)$ gives $1681,1907$ with signs $+,-$. The negative prime 1907 permits only $u=1$ in that test and every divisor of $9769^2+4\cdot1907$ misses $-9769\bmod7628$. Both are controls outside the full exclusion.

The December 13 refresh included [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [ceiling fractions](https://arxiv.org/abs/2605.04551v3), [OpenAI math](https://github.com/openai/math/blob/main/history.md), [Pasky's AI research](https://github.com/pasky/erdos-straus), [Adeel's Lean proofs](https://github.com/Adeel-19U/erdos-straus-lean), [depth work](https://github.com/planicrand/erdos-straus-depth-lean) and [notebooks](https://github.com/Tne-max/erdos-straus-solver). OpenAlex was rate limited. No external computational claim enters the proof.
