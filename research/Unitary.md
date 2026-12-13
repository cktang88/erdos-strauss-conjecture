# Opposite divisors at a fixed reciprocal offset

[Lean proof](../ESC/Unitary.lean) · [Current reduction](Leaves.md) · [Numerical controls at 11](reviews/Leaves.md)

Fix a prime satisfying `Leaves.Core` and suppose the shorter fixed branch `Leaves.First` fails. For every $t$ with $pt+1=4K$, the following are equivalent by `ESC.Unitary.iff_divisors`.

* Some $x,y$ individually divide $K$ and satisfy $t\mid x+y$.
* There is a factorization $K=dav$ with $1<a<v$, $\gcd(a,v)=1$, $J(d,p)=-1$, $d\ge11$, $2ad<p$, $t\equiv3\pmod4$, $t^2\le4da^2$ and $t\mid 4da^2+1$.

Thus $a$ is a unitary divisor **of $K/d$**. We do not need to prescribe $d$ when looking for a pair. The offset $t$ stays fixed even for composite $t$. Under these hypotheses, every hit satisfies the short bound $dt^2<p^2$ for the resulting $d$.

## Derivation

The identity $4dav=pt+1$ makes $4da$ invertible modulo $t$. Hence $t\mid a+v$ is equivalent to $t\mid 4da^2+1$ by `root_iff`. For arbitrary divisors of $K$, cancel their gcd, which is coprime to $t$. The resulting coprime factors divide $K$ jointly by `of_divisors`. For an existing factorization, `normalize` absorbs the gcd squared into $d$ and orders the two factors. Equality would leave $(1,1)$ and $t\mid2$, impossible.

Write $a+v=tu$ and $st=4da^2+1$. Then
$$
p+s=4dau,\qquad (p-s)t=4da(v-a)-2>0.
$$
This gives $2ad<p$. If $a=1$ then the third [unit row](One.md) applies. [Character transfer](../ESC/Remaining.lean) gives $J(d,p)=-1$, hence $d\ge11$. A common negative prime at $s=t$ gives [Type II](DistinctRows.md). If $s<t$, the triple $(dau,duv,pdav)$ solves at the fixed offset $s$. The [fourth filter](../ESC/Fifteen.lean) gives $s\ge19$, so this would be a shorter fixed hit. The only possibility left is $t<s$. These arguments are in `ordered`.

At $p=12721$, $t=11$, $K=34983$, the pair $(117,3887)$ divides $K$ individually but has product $13K$. Its sum is $4004=364t$. Cancelling 13 leaves $a=9,v=299,d=13$, giving $s=383$. This tests the manipulation. A [unit hit elsewhere](reviews/Leaves.md) excludes this input from the hypotheses of the full equivalence.

## Scope and comparisons

`conjecture_iff_remaining` proves that the conjecture is equivalent to finding such a primitive hit at some offset for each remaining prime. The absence of any opposite pair forces the support of the divisors of $K$ to be disjoint from its negative at that offset. No argument here forces the supports to intersect.

[Dahan's cancellation](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3134) and [divisor encounter at fixed coefficient](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3299-L3307) supply the comparison. Dahan's separate [unitary co-divisor construction](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L2909) concerns the full row. [OpenAI's deterministic subset estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/DeterministicSubsetResidues.lean#L14-L29) permits exceptional moduli and requires prescribed prime blocks. [Depth-zero analysis](https://github.com/DiVitoTommaso/egyptian-fractions-depth), [finite sieves](https://github.com/Adeel-19U/erdos-straus-lean) and [the notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) do not provide an arbitrary reciprocal offset hit. The arXiv update query on December 13, 2026 UTC still returned [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) first for the exact unaccented phrase. No external theorem is assumed.
