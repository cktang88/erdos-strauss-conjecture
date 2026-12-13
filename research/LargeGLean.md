# When a large prime fixes the offset

[Local Lean proof](../ESC/LargeG.lean) · [Paper argument](LargeG.md) · [Independent arithmetic check](reviews/LargeG.md)

For $t\equiv3\pmod4$ and a prime $q>6t$ dividing $pt+1$, [Adeel-19U's arithmetic entries](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Optimality/GTable.lean#L98-L107) have $k\mid6$, $a\mid k$, $e\mid a+(k/a)q$ and $4k\mid e+1$. The local theorem `orientation` excludes $q\mid p+e$ and proves $q\mid pe+1$ exactly when $e=t$. The theorem `witness_iff` eliminates the existential $e$. These statements do not need $p$ prime or $p\equiv1\pmod{24}$. The latter congruence matters when constructing a solution from a surviving entry.

* In the direct case $L=(a+(k/a)q)/e$ satisfies $L\equiv at\pmod q$ and both sides are below $q$. The resulting equality gives $a+(k/a)q=aet$. Since $et\equiv1\pmod4$, this would make $4\mid k/a$, impossible.
* In the inverse case $e\equiv t\pmod{4q}$. If $e\ge4q$, then $L=1$, so $a\equiv t\pmod q$ and hence $a=t\ge3$. But then $e=a+(k/a)q\le6+2q<4q$.

**The coefficient 6 is sharp for excluding direct entries.** Theorem `boundary` gives one at $q=6t-1$ by setting $k=a=6$, $e=q+6$. Theorem `example_1201` checks $p=1201,t=3,q=17$. For arbitrarily large examples, on paper take primes $q\equiv17\pmod{24}$, put $t=(q+1)/6$, then choose a prime $p\equiv1\pmod{840}$ with $p\equiv-6\pmod q$ by CRT and Dirichlet. The ratio $q/t=6-1/t$ tends to 6. These examples assert no failure at earlier offsets.

## Scope and revisions

The [general soundness proof](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Optimality/GGeneral.lean) and enumeration were unchanged from [104d1d8](https://github.com/Adeel-19U/erdos-straus-lean/tree/104d1d86c80fabe5644eb4b34c292431d59daa9e) to the December 13 UTC update above. This file proves the arithmetic specialization locally, without importing that project or assuming its overall conjecture. I also checked the [December OpenAI release](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), [covering trees](https://github.com/DiVitoTommaso/egyptian-fractions-depth/tree/175b2921309137a98f9bc0351b0752f479b43ae5), [Pasky's AI project](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [the corridor notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420), and [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2). Nothing in the reduction supplies a prime satisfying the remaining divisor condition.
