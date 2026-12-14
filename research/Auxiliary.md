# An integral change of the three lengths

The norm-three seed in [Orthogonal](Orthogonal.md) can serve as an auxiliary vector in a new plane. Here is a forward construction on paper. The outstanding problem is to hit a prescribed prime.

Choose independent integer vectors $u,w$ and put
$$
s=u\cdot u\equiv3\bmod4,\quad L=w\cdot w,\quad b=u\cdot w,\quad d=Ls-b^2.
$$
Suppose $\gcd(b,s)=1$. Choose any positive even integer $g$ with $gb\equiv1\bmod s$. Set
$$
k=\frac{b+gd}{s}u-w,\qquad v=\frac{1-gb}{s}u+gw,\qquad e=\frac{1+g^2d}{s}.
$$
These coefficients are integral since $d\equiv-b^2\bmod s$. Dot products give
$$
u\cdot v=1,\quad u\cdot k=gd,\quad v\cdot k=0,\quad v\cdot v=e\equiv3\bmod4.
$$
For every positive integer $t$ with $p=2tgd-s>0$, take the residual vectors
$$
u,\qquad u-2tk,\qquad -pv.
$$
They are dependent and all three mutual dots equal $-p$. Their squared norms are $3\bmod4$ since $p$ is odd. Take each denominator equal to $(p+\|u_i\|^2)/4$. Since $p\equiv1\bmod4$, these are integers. The determinant of the Gram matrix is zero and equals $16(4xyz-p(xy+xz+yz))$.

At $2521$ take the original first vector after signed permutation and padding, $w=(1,0,1,-1)$. With $u=(3,3,2,1)$ one gets $s=23,b=4,d=53$. Choosing $g=6,t=4$ gives $k=(41,42,27,15)$ and $v=(3,-3,4,-7)$. The resulting denominators are $(636,69748,131876031)$. All three original lengths change.

**Exact scope.** The [remaining Type I test](Remaining.md) has $se=1+4a^2d$ and $s+p=4atd$. Given those parameters set $g=2a$, choose the centered inverse $b$ of $g$ modulo $s$, and put $L=(d+b^2)/s$. This is a positive integer and $L\le d/s+s/4$. The positive integral form with Gram entries $s,b,L$ embeds in five dimensions by [Hoffmann, Theorem 3.3](https://arxiv.org/pdf/1902.07109v2). Thus some auxiliary vector always exists given these data. Conversely the construction has exactly these two identities with $a=g/2$. No existence argument for such data at arbitrary $p$ is supplied.

**The restriction $L=3$ fails at $8521$.** For an exhaustive test take each denominator $x$ from all 52 sorted solutions of $4/8521$ by [the product enumeration](../scripts/least_supplier.py). Since $x=(p+s)/4=tgd/2$ for the first vector, take every $d\mid x$, set $s=4x-p$ and test whether $3s-d=b^2$ for an integer $b$. For both signs check all even $g\mid2x/d$ for $gb\equiv1\bmod s$. None succeeds. The [replay](../scripts/auxiliary_frame.py) checks all 122 distinct denominators, including multiples of $p$. Allowing $L=2$ works with $w=(1,1,0,0),u=(9,7,5,2)$ and $s=159,b=16,d=62,g=10,t=7$, producing $(2170,116312,707924680)$. One can ask how to choose the auxiliary norm in advance, with a criterion stronger than rewriting the original test.

## Why the three lengths changed

For $p\equiv1\bmod24$ prime, let $x_0=(p+3)/4$. Suppose no exact solution uses $x_0$. Every positive integral triple with $x=x_0$ and $4xyz-p(xy+xz+yz)=1$ then has **no denominator** in common with any exact solution. All three entries are coprime to $p$ and $y,z>px_0/3$ since $(3y-px_0)z=px_0 y+1$ and likewise for $z$.

Indeed in an exact solution with smallest denominator $X$, we have $x_0+1\le X\le3p/4$. At least one denominator is a multiple of $p$, and $X$ is not. Any other denominator $Y$ coprime to $p$ leaves the third equal to $pZ$. Here $H=4XY-p(X+Y)=XY/Z$ and $(X+Y)/H=(4Z-1)/p$ is a positive integer congruent to 3 modulo 4. Thus
$$
Y\le\frac{(3p+1)X}{3(4X-p)-1}\le\frac{(3p+1)(p+7)}{80}<\frac{p x_0}3 .
$$
The middle bound uses monotonic decrease in $X$, and the final inequality holds for $p\ge 73$. This rules out even a two-vector repair along the entire $x_0$ row when $x_0$ is blocked.

The December 13 scan checked [arXiv's latest result in the query](https://arxiv.org/abs/2611.14167v2), [Lean repositories](https://github.com/search?q=erdos-straus+language%3ALean&type=repositories), [notebooks](https://github.com/search?q=egyptian+fractions+language%3A%22Jupyter+Notebook%22&type=repositories), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) and [Pasky](https://github.com/pasky/erdos-straus/commit/89752005d0c30e3515dbe4e49887d30711f3cc20). The binary embedding theorem is the only research input in the reverse construction.
