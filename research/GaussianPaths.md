# Three guaranteed families of Farey paths

**Paper construction.** Let $p$ be a Mordell prime with no Type II solution. Then $p+4,p+1,4p+1$ admit primitive representations by two squares. Indeed a prime $q\equiv3\bmod4$ dividing the first or last would give $q\mid p+4r$ with $q=4i-1$ and respectively $r=1$ or $r=i^2$. A prime of the same class dividing $p+1$ gives the linear test with $(k,u)=(1,1)$. See [the eight shifts](SeedExclusion.md). Each number has at most one factor of 2, so multiplying Gaussian primes without using conjugate pairs gives primitivity.

Write $p=x^2+y^2$. For $e=1,2,4$ take $(C,D)$ representing $e^2p+4$ using the primitive representations above, doubled for $e=2,4$. Choose $C,D$ with the parities of $ex,ey$. Then
$$
M_e=\frac12\begin{pmatrix} C+ex&D+ey\\ey-D&C-ex\end{pmatrix},\qquad
\det M_e=1,\qquad \|M_e\|_F^2=e^2p+2 .
$$
Taking absolute values of the entries preserves the absolute determinant since the diagonal products differ by one. Each row and column is therefore coprime. Collect in $V$ every positive coordinate on its subtractive Euclidean path, over all representations and orientations. A zero coordinate can be skipped since its partner is 1, which appears anyway. These paths are available before assuming a solution. They use two different shifts and a variable number of operations, outside the [rational menu obstruction](QuadraticMenus.md).

**Open test.** For $a,d\in V$, $2ad<p$ and $(d/p)=-1$, take $h=4ad$, $r=-p\bmod h$, $t=r^{-1}\bmod h$, $c=(rt-1)/h$. Seek $a\ge c$ with $r$ or $t$ dividing $a-c$. This uses coordinate products and no factor search once the paths are given. If $r\mid a-c$, increase $t$ by $h(a-c)/r$. Otherwise increase $r$ by $h(a-c)/t$. The new pair satisfies $rt=4a^2d+1$. Put $u=(p+r)/h$ and $v=tu-a$. Then $rv=pa+u>0$ and $4udav=p(a+v)+u$, giving denominators $uad,uvd,pavd$. This is the [inverse identity](Inverse.md) with both factors proposed by the paths.

**Experiments.** At 2521, $V$ has 103 elements. No single element as $g$ passes even the full inverse test. Yet $a=2,d=29$ give $r=31,t=15$, hence the denominators $638,51997,23833534$. With all three primitive representations available, the paired test passed for all 474 Mordell primes between 1000 and one million and 916 between one and twenty million at which the early filters found no solution on rows 3, 7 or 11. These are finite tests. No Type II failure is claimed. The paths can contain long initial intervals. Before inferring any special role for them, compare with unrelated paths of the same length and search for failures at primes with short Euclidean paths.

**Control and decision.** [Reproduce the comparison](../scripts/gaussian_paths.py) with Python integers. For each of the same 1,390 primes I substituted the ordinary interval from 1 through $\#V$. It passed at all 1,390 too. Restricting to the longest initial interval contained in $V$ passed at 1,326. This matches set size for the first comparison. It makes no claim of equal running time or equal numbers of admissible pairs. The data give no reason to prefer the paths by coverage on this sample.

[Lean](../ESC/GaussianPaths.lean) proves that an integral matrix of determinant one and squared norm $n+2$ exists exactly when both $n$ and $n+4$ are sums of two squares. For Mordell primes under QuickII failure it proves this for $n=p,4p,16p$. Primitivity of the sum-of-squares inputs and the selection of particular path coordinates are outside this theorem.

## Can an automatic matrix perform the transfer?

The [change from three terms](Thirds.md) calls for integers $E,F,t>0$ with $EF\equiv1\bmod t$. These give the actual matrix
$$
U=\begin{pmatrix}E&q\\t&F\end{pmatrix},\qquad EF-qt=1.
$$
Set $R=p(p+t)$. For $p\equiv1\bmod12$ we need $t\equiv11\bmod12$. The remaining test on $U$ is exact for the possibly unreduced data of **RatioTransfer.move**. Seek $A,b>0$ such that
$$
t\mid EA+b,\qquad \mathrm{lcm}(3E,4F)\,A b\mid R.
$$
Indeed put $r=(p+t)/3$, $k=(p+t)/4$, $s=R/(3EAb)$ and $w=R/(4FAb)$. Then $pr=(EA)bs$, $pk=A(bF)w$ and $3Es=4Fw$. The top equation also implies $t\mid A+bF$. Conversely the data of the transfer supply exactly these conditions. No search is needed to turn such a certificate into a triple.

**The matrix itself cannot always be used unchanged.** At 2521 the only nonnegative matrices at the three specified norms with $E,F>0$ and $t\equiv11\bmod12$ give the following tuples $(E,F,t,q)$.
$$
(1,36,35,1),\quad(36,1,35,1),\quad(14,84,47,25),\quad(84,14,47,25).
$$
All four fail even $\mathrm{lcm}(3E,4F)\mid R$. At 1201 there are none. The [integer enumeration](../scripts/gaussian_paths.py) uses $q=(EF-1)/t$ and bounds each entry by the square root of the required squared norm. At both primes the [forward search](../scripts/thirds.py) gives working matrices at $t=23$ with $(E,F)=(8,3)$ and $(4,6)$ respectively. They have different norms. These primes have Type II solutions, so these controls concern direct use of the matrices under the sum-of-squares conditions alone.

**Trying the whole reduction.** [The second check](../scripts/matrix_transfer.py) takes all nonnegative starting matrices, including those from imprimitive sums of squares. Close the set under any row or column subtraction keeping the entries nonnegative. At 2521 a successful matrix appears with $(E,F,t,q,A,b)=(8,3,23,1,2,53)$. At 3361 there are 36 starting matrices, 1,935 after closure and 137 with eligible $t$. Eighteen pass $\mathrm{lcm}(3E,4F)\mid R$ and **none** pass the full certificate, even with unreduced ratios allowed. The one-sided search succeeds outside this closure with $t=107$, giving $(867,27234,1556069058)$. This defeats the proposed rule on the sum-of-squares inputs alone. Requiring global Type II failure would be stronger.

**Sources.** December 14 UTC. [Marín's December 9 Lean project](https://github.com/karlesmarin/zagier-windmill-lean/tree/269e9f453f26453df68dff83a2a81c4dc8c3e06c) and [Rickards on topographs](https://arxiv.org/abs/2408.14405v3) motivated the Farey viewpoint. The construction here uses only the displayed determinant and the two-squares theorem. I also checked [ceiling fractions](https://arxiv.org/abs/2605.04551v3), [Pasky](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [AI results](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [recent Lean work](https://github.com/derekblair/math-proofs/commit/210af353f3d165c5b15d45dde1bf2db48818f9df), [OpenAI](https://github.com/openai/math/pull/8) and [notebook listings](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). OpenAlex returned 503 and Problem 242 returned 403.
