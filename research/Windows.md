# Four adjustable searches for Type I

[Lean proof](../ESC/Windows.lean) · [Independent review](reviews/Windows.md) · [Derivation of the parameters](Remaining.md) · [Type II tests](Transfer.md)

For a prime $p=4M+1$ with $3\mid M$, choose any natural numbers $S,E,B,C$ satisfying

$$5p^3\le8SEB^2C.$$

Theorem `ESC.sol_iff_windows` says that $4/p$ is a sum of three unit fractions **if and only if** one of the two short Type II tests succeeds or one of the following four tests succeeds. All variables are positive. Each outer limit is exclusive.

| Outer index | Factor search | Check |
|---|---|---|
| $s<S$, $s<p$ | If $x=(s+p)/4$ is integral, take $r\mid x^2$ | $s\mid p^2+4r$ |
| $e<E$ | Factor $(pe+1)/4=avd$ when integral | $e\mid a+v$ |
| $b<B$ | Choose $u\mid b$, then $s\mid p^2+4bu$ with $s<p$ | $4b\mid s+p$ |
| $c<C$ | Write $c=ua$, then choose $s\mid ap+u$ | $4c\mid s+p$ |

For equal limits take the least $N$ with $8N^5\ge5p^3$. The number of **outer indices** in the four rows is at most $4(N-1)$. Actual cost depends on factoring and on the sizes of divisor lists. The exponent comes from [Elsholtz–Tao, §3](https://arxiv.org/abs/1107.1010). The adjustable limits let a search allocate more indices to rows where factorizations are cheap.

## Why the four rows suffice

If a solution exists and the Type II tests fail, [the linear reduction](../ESC/Remaining.lean) supplies $s+p=4uad$, $sv=ap+u$, $s<p$, $ue=a+v$ and $se=4a^2d+1$. Put $b=ud$ and $c=ua$. We get

$$8seb^2c\le 8(5a^2d)(ud)^2ua=5(2uad)^3<5p^3.$$

Thus one of the four coordinates lies below its limit. The first and third rows use $s\mid p^2+4u^2d$ with $r=u^2d\mid (uad)^2$. Multiplying $s+p=4uad$ by $v$, inserting $sv=ap+u$ and cancelling $u$ gives $4avd=pe+1$ for the second row. The last row uses the starting equations directly.

Conversely, a third-row hit has $b=ud$, $s+p=4ba$. Set $x=ba$ and $r=bu$, so $r\mid x^2$. This has the same arithmetic as the first row. In either case $0<s<p$ makes $s$ coprime to $p$, so [the square-divisor theorem](../ESC/TypeII.lean) applies. In the second row set $u=(a+v)/e$. Then $4uadv=ap+u+pv$, yielding denominators $duv,pdav,dau$. The fourth row gives a linear witness immediately.

The universal statement [`WindowCoverage`](../ESC/Windows.lean) requires a hit only at residual primes where both Type II tests fail. `conjecture_iff_windows` proves the equivalence to Erdős–Straus. The step that forces any hit remains open.
