# When both linear exclusions miss a Type II transfer

[Lean](../ESC/ForbiddenPair.lean) · [Remainder pair](RemainderPair.md) · [Two complementary tests](../ESC/TwoShift.lean)

**Checked obstruction.** Let $p=4M+1$ be prime, $6\mid M$ and suppose QuickII fails. For any $g>0$, if
$$
4g\mid s+p,\qquad s\mid p+g\quad\text{or}\quad s\mid gp+1
$$
with the first condition required in both cases, then
$$
g\nmid p-1,\qquad 4\mid g\ \Longrightarrow\ g\nmid 4M^2.
$$
This is **ForbiddenPair.exclude**. In particular **at determinant one neither remainder index can divide $p-1$**. If an index is $4d$, some prime power in $d$ must have exponent greater than twice its valuation in $M$. This can exclude an entire pair even when the two Type II tests on its own linear forms both fail.

## Proof and scope

For $g=4d$, it suffices to assume $4d\mid s+p$. Put $4h=s+1$. Then $d\mid h+M$, so $d\mid h^2$ exactly when $d\mid M^2$ by the difference of squares. On $s\mid p+4d$ this gives the dual test at $(h,d)$. On $s\mid4dp+1$ this gives the complementary test at $(h,d)$, hence the dual test at $(h,h^2/d)$. Both imply QuickII by [transfer](../ESC/Transfer.lean), even if $h$ exceeds the search cutoff. This proves the square exclusion. When $g\mid4M$ and $4\nmid g$, evenness of $M$ implies $g\mid M$. Thus $4g\mid s+1$ and [the original linear test](../ESC/Linear.lean) already gives QuickII. All three Lean theorems checked using only standard axioms.

For a [remainder match](RemainderPair.md) with $c=1$, the identity $4dab=p(a+b)+1$ gives $(4da-p)b=pa+1$ and $(4db-p)a=pb+1$, so the exclusions apply separately to $g=a,b$. For $a=1$ and arbitrary $c$, use $(4cd-p)b=p+c$ and apply the first orientation to $g=c$. For $a,c>1$ the argument does not generally apply to $g=ac$. In particular multiplying the linear form by $a$ changes its constant as well as its slope.

## A genuine cross-check on paper

At the Mordell prime $4561$ the determinant-one match has $(a,b,d)=(36,59,51)$ with remainders $25,18$. Its two linear forms are
$$
36p+1=2783\cdot59=11^2\cdot23\cdot59,\qquad
59p+1=7475\cdot36=2^2\cdot3^2\cdot5^2\cdot13\cdot23.
$$
Enumerating divisors in each gives the displayed label as its unique $-p$ residue modulo $4a,4b$ respectively, and no divisor $-1$ in either test. Even $p+36=4597$ is prime and has no divisor $-1\bmod144$. Yet $36\nmid4560$ while $9\mid1140^2$. At $s=2783$ the complementary test gives $h=696$ and $h^2/9=53824$, with $2783\mid4561+4\cdot53824$. Thus the same label witnesses Type II by a different factorization. This example tests the mechanism without assuming a prime surviving the complete search.

**Next test.** A reduction to determinant one would still have to find indices outside these divisor supports. For nonunit $a,c$, a transfer at the same $s=4h-1$ must instead supply $r\mid h^2$ with $4ar\equiv c\bmod s$ when $\gcd(a,s)=1$. The unit constructions use $r=d$ or its exact complementary factor. They do not produce the requisite mixed ratio in general.

## Source refresh

The [OpenAI arithmetic tensor scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) and [Euclidean tensor scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) provide no direct pointwise divisor theorem. I retained the same integer label throughout. [Dahan's two linear forms](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) already underlie the local complementary tests. The refresh also checked [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [OpenAlex cross-shift result](https://doi.org/10.5281/zenodo.23760688), [Pasky](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Adeel's Lean](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) and [notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). No external claims were imported.
