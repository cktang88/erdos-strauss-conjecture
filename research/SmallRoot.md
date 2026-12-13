# The reciprocal branch below 19

[Lean proofs](../ESC/SmallRoot.lean) · [Root criterion](Leaves.md) · [Joint restrictions](SmallK.md)

At a prime satisfying `Leaves.Core`, every reciprocal root at an offset below 19 has $t=11$ and $p\equiv1\pmod5$. **Two independent tests on the factorization of $K=(11p+1)/4$ suffice to handle this branch.**

1. Some prime $q\mid K$ is 2 or 6 modulo 11.
2. Some divisor $x\mid K$ is 4 modulo 11.

Together the tests define `SmallRoot.Pattern p`. Theorem `pattern` proves necessity for a root at 11 under the stated hypotheses. Theorem `Pattern.solve` gives a solution for every prime $p\equiv1\pmod4$ passing these two tests. They can use the same prime occurrences. No condition $qx\mid K$ is required. Under `Core` and failure of `First`, [normalization](Unitary.md) turns the produced opposite pair into an ordered shorter root at the same offset. Thus `iff_pattern` gives the exact equivalence with `Unitary.HitAt p 11` in this setting.

## Necessity

Write $pt+1=4dav$ with $t\mid4da^2+1$. Subtraction modulo $t$ gives $t\mid a+v$ because $4da$ is invertible there. The [third unit test](../ESC/One.lean) excludes every divisor of $dav$ congruent to $-1$ modulo $t$. Applying it to $av,d,da,dv$ in turn gives
$$
a^2\not\equiv1,\quad 4a^2\not\equiv1,\quad 4a\not\equiv1,\quad 4a\not\equiv-1\pmod t.
$$
These restrictions hold even for composite offsets. This formalizes the argument in the [earlier review](reviews/Leaves.md).

A negative prime factor $q$ of $d$ exists by the sign of $d$ in `Root`. At $t<19$ the [small-offset theorem](../ESC/SmallK.lean) forces $t=11$ and $q\equiv2,6\pmod{11}$. The joint restriction for $p\equiv4\pmod5$ excludes both residues. At 11, the root congruence and four restrictions give exactly the following candidates modulo 11.

| $d$ | $a$ | $v$ | An $x$ in class 4 |
|---:|---:|---:|---|
| 2 | 2 | 9 | $da$ |
| 2 | 9 | 2 | $dv$ |
| 6 | 4 | 7 | $a$ |
| 6 | 7 | 4 | $v$ |

## Sufficiency

Write $K=xy$. Then $y\equiv9\pmod{11}$ since $K\equiv3$ and $x\equiv4$. By primality $q$ divides $x$ or $y$. Take the indicated pair $A,B$.

| Split | $q\equiv2$ | $q\equiv6$ |
|---|---|---|
| $x=qz$ | $q,y$ | $1,qy$ |
| $y=qz$ | $1,z$ | $x,z$ |

In each case $AB\mid K$ and $11\mid A+B$. The second [window](../ESC/Windows.lean) produces a solution. At $p=12721$, $K=3^2\cdot13^2\cdot23$, one can take $q=13$, $x=169$. Here $qx\nmid K$. The pair $13,207$ works. At $p=534601$, $K=3\cdot523\cdot937$ has both prime classes but lacks divisor class 4. These are local arithmetic controls. Both primes have solutions elsewhere.

## Sources

The December 12 Chicago search checked [Elsholtz–Tao](https://arxiv.org/abs/1107.1010), [Dahan](https://arxiv.org/abs/2611.08717), [Trybushnyi](https://arxiv.org/abs/2611.14167), GitHub Lean projects and [the search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). OpenAI's [deterministic residue theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/DeterministicSubsetResidues.lean#L14-L28) allows exceptional moduli. The [unit mixing identities](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/CompositeUnitMixing.lean) concern averages over units. Here the two tests are pointwise and elementary. No external theorem is assumed. Neither test forces any hit at a prime whose longer rows all miss.
