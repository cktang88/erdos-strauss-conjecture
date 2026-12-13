# Which marked divisors are still needed?

[Lean reduction](../ESC/ResidualMark.lean) · [Unscaled divisor test](../ESC/Hinge.lean) · [Review of the test](reviews/Hinge.md) · [Review of the reduction](reviews/ResidualMark.md) · [Both branches on one row](SquareRow.md)

## Starting at the conjecture

**ResidualMark.conjecture_iff** reduces the full conjecture to the following implication. Write $p=4M+1$ for a prime in the six Mordell classes. Assume no [direct transfer](Origins.md) and no signed divisor as defined below. Find one positive $\rho$ such that
$$
J(T_M(\rho),p)=-1,\qquad T_M(\rho)=\rho/\gcd(\rho,M^2)
$$
and there is exactly one $1\le j\le M$ with
$$
X=M+j,\quad \rho\mid X^2,\quad \rho\nmid 2X,\qquad 4j-1\mid4\rho+1.
$$

It suffices to produce **one** such divisibility hit. [Vieta descent](UniqueMark.md) supplies uniqueness of the index at this divisor. The character is automatic. [Minimum](Minimum.md) gives a route at the stated target. There can be several different successful divisors for one input.

## The signed divisor

At $m\equiv3\bmod4$ seek a divisor **of the full product** with
$$
A\mid pm+1,\qquad m\mid A+2,\qquad J(A,p)=-1.
$$
**Hinge.exact** proves equivalence, for $p\equiv1\bmod8$, to a factorization $pm+1=4dab$ with $m\mid a+b$ and $b\in\{1,2\}$. For prime $p$ this produces a source at $p$ by **Hinge.source**. Normalizing the input gives a nonsquare divisor of $p$, which must be $p$.

Write $AB=pm+1$. Multiplication by $B$ gives $m\mid2B+1$. If both factors are even take $(a,d,b)=(A/2,B/2,1)$. If $8\mid A$ take $(2B,A/8,1)$, and if $8\mid B$ take $(A,B/8,2)$. These exhaust the cases with $m\equiv7\bmod8$. If $m\equiv3\bmod8$ and one factor is odd, $J(A,m)=J(-2,m)=1$. The odd factor divides $(pm+1)/4$, so its characters at $p$ and $m$ agree. The two factors are mutual inverses at both moduli. This contradicts the required negative sign. For the reverse implication use $A=2a$ for $b=1$ or $A=a$ for $b=2$. The product $ab$ has negative symbol by **pair_sign**.

This test was motivated by [Pasky's continued fraction argument, Theorem 4.5](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/DEDEKIND_ES.md#L130-L155). For example, in a negative continued fraction $[x,2,y,z]$ put $m=2y-1$, $A=mz-2$, $B=mx-y$. Its numerator $p$ satisfies $pm+1=AB$. The Lean test applies whenever $y$ is even, $p\equiv1\bmod8$ and $A$ has negative symbol. The continued fraction observation is on paper. No general bound on continued fraction length is used.

## From an arbitrary mark to the signed test or a repeated factor

Reduce $X/\rho=u/a$ in lowest terms. Since $\rho\mid X^2$, **factor** yields
$$
X=uad,\qquad \rho=a^2d,\qquad \gcd(a,u)=1.
$$
With $s=4j-1$ the mark gives $sm=4\rho+1$. Then **decode** gives
$$
pm+1=4da(um-a),\qquad v=um-a>0.
$$
Thus $a+v=um$. If $\rho\mid2X$ then $a\mid2$, producing the signed divisor. If the test fails, $a\ge3$ and also $v\ge3$ by symmetry. In particular a squarefree $\rho$ cannot work. **signs** uses $J(d,p)=-1$ from the linear sieve. Every divisor of $M$ has character $+1$ at $4M+1$. Splitting the gcd removed from $\rho$ into two divisors of $M$ gives the sign at $T_M(\rho)$.

The outstanding issue is constructing the initial mark. Neither its canonical normalization nor uniqueness proves its existence.
