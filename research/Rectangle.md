# A cancelling pair and a rank-one rectangle

**Paper result.** Let $p=4t+1$ be prime. Start with signed labels
$$
(t,-pt,Q,-Q),\qquad \frac1t-\frac1{pt}=\frac4p.
$$
Every positive solution of Erdős–Straus can be reached by the following operations with **rational** $Q$. Two disjoint replacements and a merge preserve the sum of reciprocals.
$$
(t,-Q)\longrightarrow(x,y),\qquad (Q,-pt)\longrightarrow(u,v),\qquad
(y,v)\longrightarrow w .
$$
All four new labels can be positive integers with $xv=uy$. Hence the conjecture on these primes is equivalent to finding a positive integer rank-one rectangle whose reciprocal sum is $4/p$ and whose second column merges to a single unit fraction.

## Proof

Given a positive triple $x,u,w$, relabel to have $p\mid w$. At least one label is divisible by $p$ by the cleared equation, and three are impossible since multiplying the equation by $p$ would give $4\le3$. If two are divisible by $p$, they have equal valuation since the reduced residual $4/p-1/x$ at the prime-to-$p$ label $x$ has denominator of valuation one. Unequal valuations would give a reduced denominator of valuation at least two.

Thus $u\mid wx$ and $x\mid wu$. Away from $p$ this follows directly from $4xuw=p(xu+xw+uw)$, and the $p$-part follows from the preceding paragraph. Set
$$
y=w(x+u)/u,\qquad v=w(x+u)/x,\qquad Q=pt(x+u)/(px+u).
$$
Then $xv=uy$ and $1/y+1/v=1/w$. The first pair contributes $4u/(p(x+u))$ and the second $4x/(p(x+u))$, proving all the replacements. Conversely such a rectangle with a merge yields the required triple directly.

For coprime $a,b$ with $x:u=a:b$, the denominator of $Q$ in lowest terms is
$$
\frac{pa+b}{\gcd(pa+b,4pt^2)}.
$$
Indeed $Q=pt(a+b)/(pa+b)$ and modulo $pa+b$ the numerator is congruent to $-4pt^2a$, with $a$ a unit there. The integer restriction is an extra condition on this representation. At $p=1201$ the triple $(306,15980,172727820)$ gives $Q=172583700/11279$ in the displayed order.

## A concrete escape from a positive pool

[Pasky's four-term search, §2](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/DESCENT.md) reports that even pooling and recompleting arbitrary pairs from the positive greedy and diagonal seeds closes at 133 labels at $p=322030801$ with no three-term exit. A signed four-term start succeeds here **even with integral $Q$**. Use
$$
t=80507700,\qquad Q=25427382982337700,\qquad
\begin{pmatrix}
80507764&101678327144732\\
1322224966109587164&1669921209872662533406932
\end{pmatrix}.
$$
The second column merges to $w=101678327138541$. No final label $z$ can occur in a triple retaining $t$ or $-pt$. Indeed neither $z+pt\mid(pt)^2$ nor $z-t\mid t^2$ holds for any of the three labels. This checks the two possible residual sums $-1/(pt)$ and $1/t$.

[Theorem F of Pasky's formal closure](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/FORMAL_CLOSURE.md) reports a conditional obstruction under Schinzel H to replacing two terms at a time in the signed **three**-term seed. This construction starts with four signed slots and allows an adjustable cancelling pair. It does not give a rule for producing the rectangle from $p$. In the proof above $Q$ is computed from an existing solution.

## Source check

December 13 evening, Chicago. Searches included [Lean work on Problem 318](https://github.com/lluiseriksson/jsp-000264-lean/tree/f96573f001711d3a69bee207644b02e17e331b94), [Problem 317 code](https://github.com/shravanpahune3/erdos317-supplement/tree/59d945362947a264c25c7fc24fbd13e513168365), [Trybushnyi](https://arxiv.org/abs/2611.14167v2), [Jiang's withdrawn v2](https://arxiv.org/abs/2609.09204v2), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [AI catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) and [notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). Problem 242 and OpenAlex returned 403 and 503. The rectangle proof and control use elementary arithmetic independent of those external claims.
