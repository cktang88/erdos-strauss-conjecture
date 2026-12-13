# Why a divisible crossing takes a full prime power on one side

[Lean](../ESC/PivotPath.lean) · [Original path test](TensorHeight.md) · [Goal](RemainderPair.md)

**One cross suffices** at $N=q^n$, $q$ prime, $n>0$, if $q\nmid p$ and the signed gap at the cross is divisible by $q$. The direction matters. No bound on that gap and no divisibility at the reverse cross are needed. There is a cost to this simplification. One side must match a pivot direction to the **full** precision $N$. This excludes using only short, distinct labels in the construction below.

## Checked statements

Write $F_i=\lfloor p/i\rfloor$, $r_i=p\bmod i$, $C(i,v)=iv-i r_v-v r_i$, $S(x,i)=x r_i-i r_x$, $P=C(x,y)$ with $q\nmid P$. For candidates $(i,j,k)$ and $(u,v,l)$ use the [retention conditions](TensorHeight.md) on both, including the height, positive targets and quotient divisibilities. The cross $i\to v$ means $N\mid S(x,i) S(y,v)$ by the minor identity.

The key identity, `primitive`, is
$$
Pp=(xF_i+r_x)C(i,y)+(y F_i+y-r_y)S(x,i).
$$
Thus $q\mid C(i,y)$ forces $S(x,i)$ to be a unit modulo $N$. The column version follows by symmetry.

* `bridge` takes two crosses $i\to b$ and $a\to v$ through **any** middle pair $(a,b)$ with $q\mid C(a,y)C(x,b)$. In particular this holds for a retained middle pair with target divisible by $q$. If $q\mid C(a,y)$, the second cross gives $N\mid S(y,v)$. Hence $N$ divides the minor at $(u,v)$, forcing $C(u,v)=l$ by retention. The other case forces $C(i,j)=k$. A path of misses therefore has only unit targets at its interior vertices.
* `single` takes $a=i,b=v$. When $q\mid C(i,v)$ the single cross gives $q\mid C(i,y)C(x,v)$ by the minor identity. Hence one of the two endpoints works.
* `buckets` supplies the last condition automatically from $q\mid i+v$ and $q\mid F_i+F_v+1$ since $C(i,v)=(F_i+F_v+1)iv-p(i+v)$.

All five theorem axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. The controls and construction limits below are on paper.

## Construction limits

The proof of `single` via `concentrate` gives the stronger alternative $N\mid S(x,i)$ or $N\mid S(y,v)$ **before** considering any endpoints. In fact the other side is a unit modulo $q$. For positive indices with $x\ne i$, $y\ne v$, all coprime to $p$, both sides are nonzero. Indeed $r_i/i$ and $r_x/x$ are reduced fractions, so equality forces $i=x$. Also $|S(x,i)|<xi$ and $|S(y,v)|<yv$. Consequently

$$
N\ge\max(xi,yv)\quad\Longrightarrow\quad
\text{the two required cross conditions cannot hold together.}
$$

This rules out making the height condition automatic by taking $N$ huge while holding all four crossing labels below $\sqrt N$. More generally a successful cross requires $xi>N$ or $yv>N$. Given a forced side, say $S(x,i)\equiv0\bmod N$, the left pivot test already reduces to $C(i,j)\equiv k\bmod N$. Finding a partner $j$ by imposing the original height and quotient tests can therefore cost the full search for a hit. A different source of partner indices is still needed.

There is also an obstruction to a **long** dyadic path of misses when both pivot indices are odd and $p$ is odd. At any interior vertex $(a,b)$ both sides must be even, since otherwise an adjacent cross forces a neighboring endpoint. Thus $a,b$ must be odd, since even indices have odd remainder. Now $2\mid a+b$ and $2\mid F_a+F_b+1$, so $2\mid C(a,b)$. The minor identity gives $2\mid C(a,y)C(x,b)$, contradicting `bridge`. The three-edge example in [TensorHeight](TensorHeight.md) uses an even pivot index.

## Single-cross control

Take $p=2521$, $N=8$, $x=1,y=2$ and endpoints $(159,7,2)$, $(161,3,2)$. These are [a prime and a determinant](RemainderPair.md) where requiring determinant one fails. The signed matrix with rows $1,159,161$ and columns $2,7,3$ is

$$
\begin{pmatrix}1&6&2\\-113&2&-90\\-51&224&4\end{pmatrix}.
$$

The two quotient sums are $376,856$, both divisible by 8. Pivot products $-678,-102$ are 2 modulo 8. The side values in endpoint order are $136,106$ for the rows and $-5,-1$ for the columns. Thus $159\to3$ works and $161\to7$ fails, while the crossed sum of indices is 162 and its quotient sum is 856. The left endpoint hits and the right misses. This example tests the implication only. It was found by searching short retained pairs, with no claim that QuickII fails here.

## Source check

The [OpenAI December release](https://github.com/openai/math/pull/8) gives a [two-error estimate for products of shared indices](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269). Here the decisive extra input is primitivity of the actual row vectors. No general spectral estimate is invoked. The December 13 [Adeel commit](https://github.com/Adeel-19U/erdos-straus-lean/commit/91ef9392639e68c097af2cf242dca29322aa7443) concerns a CRT avoidance polynomial in the separate Erdős 7 directory. The check also covered [Pasky](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Type II](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984), [solver notebooks](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories), OpenAlex and arXiv searches including [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) and [ceiling continued fractions](https://arxiv.org/abs/2605.04551v3). No external pointwise crossing guarantee was used.
