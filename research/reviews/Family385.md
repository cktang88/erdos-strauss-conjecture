# December 15 · independent review of the family 385 transfer

[Program C, round on family 385](../../programs/C.md#december-15-2026--c3-testing-family-385) · [Pinned source and declared scope](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md)

Six agents first checked external sources and worked separately. Each completed analysis went to a different agent. This is an internal review of the proposed application. No agent replayed the external Lean project or verified the manuscripts in full.

| Analysis | Reviewer | Finding |
|---|---|---|
| Direct powers and reciprocal Beal | Powerful progressions | The orders $(1,0,0)$ and $(1,0,1)$ give the common-prime obstruction. The denominator construction is Type II. |
| Rational Catalan | Lean scope | The order obstruction applies even to unequal exponents. For identities over characteristic zero the polynomial degree argument below also applies. |
| Lean scope and multiplicative changes of coordinates | Rational Catalan | The comparator target uses a placeholder. The solution goes through the GCD module and the actual proof in Main. The axiom allowlist and disabled Nanoda option are configuration only. Restrict the permutation argument below to the stated generators. |
| Simultaneous comparison | Local estimates | Smith reduction and AM–GM prove the slack for nonzero integer matrices at positive leg distance. All four equal-trace pairs and both orientations were independently checked. General additions of matrices need not preserve the matching data. |
| Local estimates in the paper | Simultaneous comparison | Use $B^2<p$ to put the smallest term first. The .235 charge is a rounded upper allowance for one prescription. The comparison of leading rates gives no impossibility for optimized weights, and the repunit theorem has different hypotheses. |
| Entire interval without powerful shifts | Direct powers | Jacobi signs and inequalities checked. Keep $b$ squarefree and at least two throughout the exponential-sum step. The first alternative in Proposition 18 would give $T\ll(\log T)^{O(1)}$. An independent direct enumeration confirmed all 727 indices and 2911 shifts at $Q=2521$. |

## Scope of the algebraic obstruction

One cannot repair the normalization just by reordering products of powers of $A,B,C,p$. For independent $A,B,T$ put $T=p/(AC)$, so $p=B^2T/(1-T)$ and $C=B^2/(A(1-T))$. If $F+G=1$ identically for nonconstant Laurent monomials in the four original generators with rational coefficients, comparison of powers of $A,B$ leaves only units in $T,1-T$ and constants. Over the algebraic closure, all preimages of $0,1,\infty$ under $F$ belong to those three points. The three fibers are disjoint and nonempty. After a permutation of the input sending the fibers into order, $F=cT^d$ with $c=1$, and $T^d-1$ has $d$ distinct roots. Thus $d=1$. This only gives permutations of the normalized relation. At fixed $p$, eliminate $A$ first, then use $B\mapsto-B$ to force even exponents of $B$ before substituting $B^2=p(1-T)/T$. Adding other generators such as $A-B$ invalidates this argument.

Even allowing rational functions that are themselves signed powers identically, one cannot have a nonconstant signed Catalan identity with exponents $i,j\ge2$ other than two squares. Work in one varying parameter over the field of the others. Clear denominators to obtain pairwise coprime polynomials $U+V=W$ with the powers equal up to sign to $U/W,V/W$. Root multiplicities in $U,V,W$ are multiples of $i,j,\operatorname{lcm}(i,j)$ respectively. For $D$ the maximum degree, [Mason–Stothers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/FLT/MasonStothers.lean#L54-L61) gives
$$
D+1\le\deg\operatorname{rad}(UVW)
 \le D(1/i+1/j+1/\operatorname{lcm}(i,j))\le D .
$$
The analogous polynomial Beal identity has the same problem with three exponents at least three. These are paper arguments about identities. Powers arising only at special arithmetic inputs require separate analysis.
