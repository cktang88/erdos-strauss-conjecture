# Two external inputs and what they buy

[Conditional proofs](../ESC/OpenAITransfer.lean) · [Source audit](reviews/OpenAITransfer.md) · [Counterexamples on paper](FreshBarrier.md)

The December 12 [OpenAI release](https://github.com/openai/math/pull/8) added integer abc and extended RH. The [Jacobsthal result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/021.md) predates this merge. The local theorems take explicit hypotheses for the parts used. No proof from that repository is loaded into this Lean project. Its [toolchain](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain) is 4.34.1. We use 4.36.0.

## Escape in an affine progression

Assume the uniform Jacobsthal interval bound for integers with at most $k$ distinct prime factors. If $pt+1=4qm$, $p$ odd and $J(q,p)=-1$, the $j$th cofactor $m+pj$ has negative character. For $N>0$ coprime to $p$ translate the interval by $p^{-1}m\bmod N$. At any position where the translated integer is coprime to $N$, so is the cofactor. One of its negative prime factors must lie outside the list encoded by $N$.

The theorem with an arbitrary interval length is called **fresh**. With the OpenAI hypothesis, **short_escape** gives length at most $Ck^2/(\log\log(3k))^2$ for every $k\ge1$. The selected prime could equal $q$ if $q$ was not excluded. There is no guaranteed divisor sum. The alternative [finite estimate](Avoid.md) counts many positions for particular lists unconditionally.

## A bound on two rows together

Let $X=(p+t)/4$, $K=(pt+1)/4$ and $H=(t^2-1)/4$ be positive integers. The equality $tX=K+H$ eliminates $p$. Assuming the integer abc inequality at $\varepsilon>0$, **paired_rows** gives
$$
tX<C_\varepsilon\left(Ht\,\operatorname{rad}(XK)\right)^{1+\varepsilon}.
$$
Divide $K,H$ by $g=\gcd(K,H)$, apply abc to their coprime sum and absorb $g$ using $g\le g^{1+\varepsilon}$. This bounds the product of the distinct prime factors from below. At [534601, offset 11](reviews/SmallK.md), both rows are squarefree and have the same divisor residues $\{1,2,3,6,7\}$ with no opposite pair. Even a large radical does not imply the required congruence.

## Attribution

The local signatures restate and rename the [ClassicalABC](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ClassicalABC.lean) and [JacobsthalImproved](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/JacobsthalImproved.lean) targets, with epsilon specialized in the former. ClassicalABC credits Copyright 2025 The Formal Conjectures Authors. The [upstream license](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/LICENSE) is [Apache 2.0](../licenses/Apache-2.0.txt). Our deductions from these hypotheses were proved locally.
