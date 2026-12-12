# Review of the inverse criterion on the six prime classes

December 12, 2026 UTC. I rebuilt [Inverse.lean](../../ESC/Inverse.lean) at SHA-256 prefix `db62d072ca31` and then [InverseMordell.lean](../../ESC/InverseMordell.lean) at `843de3f8de54`, using isolated Lean 4.36 output files so the second module imports the edited first module. Importing the fresh modules and checking `of_factors`, `of_squarefree`, `of_tight`, `mordell_iff`, `conjecture_iff_mordell` and `exact_test` showed only `propext`, `Classical.choice` and `Quot.sound`.

## Audit of the new implication

The [earlier review](Inverse.md) applies to the unchanged inverse arithmetic. In the new `of_factors` the input need only satisfy
$$
d,a>0,\qquad J(d,p)=-1,\qquad 2ad<p,\qquad
s\mid4a^2d+1,\qquad 4ad\mid s+p
$$
with $p$ on a Mordell class. The previous proof used the squarefree witness only to extract these hypotheses, and the original `of_squarefree` is now a wrapper. The divisor $s$ cannot be zero since $4a^2d+1>0$.

The only small-factor input is [Mordell.small_symbol](../../ESC/PairBound.lean), which covers **every** positive $d<11$ by multiplicativity, hence forces $d\ge11$. This gives $11a\le g$ at $g=ad$. If $a=c+kz$ for $k>0$ and $z=r$ or $t$, then $z>c$ implies $a>2c$ and so $22c<g$. Thus both caps in the lifted test remain valid. The direct branch needs neither cap.

For [TightI](../../ESC/Remaining.lean), the bound needed above follows from $4ad\le4adu=s+p<2p$. The equation $se=4a^2d+1$ supplies the divisor. This argument uses no squarefree reduction, excluded offsets or Type II failure.

## Scope and converse

Every Mordell class is 1 modulo 12. Hence $M=\lfloor p/4\rfloor$ satisfies $p=4M+1$ and $3\mid M$, exactly the numerical assumptions used by `quick_or_tight` for prime $p$. Its forward disjunction becomes `QuickII M ∨ Hit p` by `of_tight`. In reverse, `QuickII` suffices by the same theorem and `Hit` suffices by `Hit.sol`. This direction does not need to reconstruct every bound imposed by `TightI`.

As an additional arithmetic check, a reconstructed inverse hit at such a prime really gives a solution with exactly one denominator divisible by $p$. Let $s,e$ denote the actual factors after any lift, $g=ad$, $u=(s+p)/(4g)$ and $v=ue-a=(pe+1)/(4g)$. The last equality follows from $se=4ga+1$, so $v>0$ and $p\nmid v$. Also $s\le4ga+1$ and $a\le g<p/2$ give
$$
0<u\le a+(p+1)/(4g)\le(p-1)/2+(p+1)/4<p.
$$
The denominators $duv,pgv,gu$ satisfy the equation since $4guv=p(a+v)+u$. Only the middle denominator is divisible by $p$. This check does not assume that a lifted $s$ stays below $p$.

For the global equivalence, [conjecture_iff_primes](../../ESC/Statement.lean) uses scaling from prime divisors, and [sol_of_not_mordell](../../ESC/Mordell.lean) covers the omitted prime classes. The result is a reformulation of the usual conjecture allowing repeated denominators. The disjunction is inclusive. A pointwise proof that some branch succeeds is still required.

I refreshed [Elsholtz–Tao](https://arxiv.org/abs/1107.1010), the GitHub Mordell and Lean repository searches and [Hughes's two-branch definitions](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean). The check of this reduction uses only the stated local hypotheses and the imported project theorems.
