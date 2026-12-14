# Three orthogonal integer vectors and a prescribed projection

**An exact geometric form.** Fix a prime $p\equiv1\bmod8$. Pick any two-square representation $p=r^2+s^2$ and let $B=(0,0,0,0,0,r,s)$. Then $4/p$ is a sum of three positive unit fractions exactly when there are three pairwise orthogonal vectors $A_i\in\mathbb Z^7$ with all of the following properties.

* The last two entries of each vector are $(r,s)$.
* Each squared length is divisible by four.
* Their real span contains $B$.

Equivalently, there are three linearly dependent vectors $u_i\in\mathbb Z^5$ of squared lengths $3\bmod4$, all pairwise dot products equal to $-p$. Any two are independent since three nonzero vectors with strictly negative mutual dots cannot have two collinear. The rank is therefore two. The entire construction is on paper.

## Readout and existence of the embedding

Write $A_i=(u_i,r,s)$, $\|A_i\|^2=4x_i$. The orthogonal projection of $B$ onto their span has squared length
$$\sum_i \frac{(B\cdot A_i)^2}{4x_i}=\frac{p^2}4\sum_i\frac1{x_i}.$$
This equals $p$ precisely for a solution. The projection condition is equivalent to dependence of the $u_i$ since an integral relation among them with coefficient sum zero would contradict independence of the $A_i$.

Conversely, from a solution $(x,y,z)$ form the matrix
$$M=4\operatorname{diag}(x,y,z)-p\mathbf1\mathbf1^T.$$
This is positive semidefinite by weighted Cauchy–Schwarz, with kernel spanned by $(1/x,1/y,1/z)$. The induced integral bilinear form on $\mathbb Z^3/(\mathbb Z^3\cap\ker M)$ is positive definite of rank two. This quotient is free since the kernel is saturated. Apply [Mordell's sum of linear squares theorem as stated by Hoffmann, Theorem 3.3(iv,v), pp. 5–6](https://arxiv.org/pdf/1902.07109v2). Every positive integral binary form $aX^2+2hXY+bY^2$ is a sum of five squares of integral linear forms. Thus this quotient embeds isometrically in $\mathbb Z^5$. The three coordinate classes give the required $u_i$.

For a given solution the least dimension of the **residual vectors** $u_i$ is exactly 4 or 5. Dimension 4 is possible precisely when
$$H=4xy-p(x+y)$$
is a sum of three squares. Indeed Mordell's four-square criterion is that the determinant of the binary lattice is a sum of three squares. The principal minor on $x,y$ is $4H$ and is that determinant times the square of a sublattice index. The three-squares theorem shows that multiplication by a nonzero square does not change the criterion. Dimension 3 is impossible even with unused coordinates. Squared lengths $3\bmod4$ there force all coordinates odd, giving lengths squared $3\bmod8$ and hence all $x,y,z$ odd. The equation $4xyz=p(xy+yz+zx)$ contradicts parity. At $p=2521$ the solution $(636,70588,5611746)$ gives $H=20168$, which reduces to $2\bmod8$ after dropping powers of four. The solution $(658,14946,131876031)$ gives $H=188=4\cdot47$, requiring five dimensions.

## A guaranteed seed misses the span condition

For every $p\equiv1\bmod24$, put $m=(p+2)/3$ and $a=p(m-1)/4$. The vectors
$$u=(1,1,1),\quad v=(-m,-m,2-m),\quad w=(a+1,a-1,-p(m+1)/2)$$
padded with zeros give all three dots $-p$, all squared lengths $3\bmod4$, and determinant of absolute value 4 before padding. This attains the least positive Gram determinant, since
$$\det M=16(4xyz-p(xy+yz+zx)).$$
Here $u\times v=(2,-2,0)$ and $w\cdot(u\times v)=4$. Projecting $w$ onto the plane of $u,v$ drops its squared length by $16/8=2$, breaking the congruence. Even allowing arbitrary changes of the other two vectors in five dimensions can fail with $u$ fixed. For $p=2521$ this fixes $x=631$, and $4/p-1/x=3/(2521\cdot631)$. If $1/y+1/z=3/L$ for $L=2521\cdot631$ then $(3y-L)(3z-L)=L^2$ forces a divisor equal to $-L\equiv2\bmod3$. Both primes of $L$ are $1\bmod3$.

The unresolved geometric task is to build an orthogonal triple spanning the prescribed vector while preserving the squared lengths modulo four. An argument confined to the three-coordinate seed is ruled out. A common orthogonal change of coordinates alone preserves the defect.

## Live sources

The December 13 evening scan (Chicago) revisited [OpenAI's release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1), [Alpöge](https://alpo.ge/), [the two-error rank formalization](https://github.com/Hatakuwatsuki/lean-two-error-rank/commit/87c1bed5f1bc97c7a3e446f2c1b40e106a17e2b6), [Adeel's new E11 finite range code](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [Collatz](https://github.com/cktang88/collatz/commit/6c23003b86894fce26944f86585dbb481388fb00), [Lean repositories](https://github.com/search?q=erdos-straus+language%3ALean&type=repositories), [notebooks](https://github.com/search?q=egyptian+fractions+language%3A%22Jupyter+Notebook%22&type=repositories) and [arXiv revisions](https://arxiv.org/abs/2611.14167v2). The applicable external theorem was the classical binary lattice result above, found through the integral linear forms search. No tensor theorem or analytic assumption enters this argument. OpenAlex returned 503, Problem 242 returned 403 and ordinary web search hit a redirect or challenge.
