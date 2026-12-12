# Changing both inverse residues at a multiple

[Lean proofs](../ESC/Change.lean) · [Inverse rows](Inverse.md) · [Fixed-pair obstruction](JacobiRows.md)

Take a prime $p$ in one of the six Mordell classes. Start from **any** eligible index $g$ of the inverse test, including a miss. Write
$$
r=-p\bmod 4g,\quad t=r^{-1}\bmod 4g,\quad rt=4gc+1,\quad
u=\frac{p+r}{4g},\quad v=\frac{pt+1}{4g}=ut-c.
$$

**A hit at $mg$ changing both least residues requires $m\ge7$.** At seven there is such a hit exactly when
$$
7\mid u+1,\qquad 11(c+r+t)=5g.
$$
Then $g=11b$ and the new row has $R=r+4g$, $T=t+4g$, $C=7b\mid7g$. No initial success is required. Thus under complete failure, every eligible row with $u\equiv6\pmod7$ avoids that specific linear equation. The restriction controls multiples of $g$ only. It does not show that some row satisfies the equation.

## Proof and small multipliers

A successful row at $mg$ supplies actual factors $s,e$ and $a,d>0$ with
$$
mg=ad,\qquad 4mg\mid s+p,\qquad se=4mga+1.
$$
This allows either lift as well as direct hits. Reducing modulo $4g$ gives $s\equiv r$ and $e\equiv t$ because inverses are unique. If both new least residues differ from the old ones then $s,e>4g$, the hypothesis called `Above` in Lean. The theorem `of_changed` checks this implication, allowing even lifts outside the search caps.

By [typeI_sign](../ESC/Remaining.lean), $J(d,p)=-1$. The [small characters](../ESC/PairBound.lean) force $d\ge11$ and also exclude $12=4\cdot3$. If both factors exceed $4g$, then
$$
(4g+1)^2\le4mga+1,\qquad 4g<ma,\qquad 4d<m^2.
$$
This proves `size` and `lower`. More precisely for $1\le m\le6$ at least one **actual** factor must be unchanged. If $s=r$ then $m\mid u$. If $e=t$ then $4mg\mid pt+1$ from the product identity, hence $m\mid v$. Theorem `small` formalizes the disjunction. In particular if $\gcd(uv,30)=1$ every index $2g,3g,4g,5g,6g$ misses whenever eligible.

For $m=7$, $4d<49$ leaves only $d=11$. Now $11a=7g$, so neither $s$ nor $e$ reaches $8g$, since the other exceeds $4g$. Their only possible values are $r+4g,t+4g$. Substituting them gives
$$
c+r+t+4g=7a,\qquad 7\mid u+1.
$$
Eliminating $a$ gives the displayed test. Conversely the test forces $11\mid g$, and setting $a=7g/11$ recovers both identities. Also $u\ge6$ gives $p=4gu-r>20g$, so $7g$ is automatically eligible. The two factors are already below $28g$ and form a direct hit. Theorems `seven_forced`, `seven_iff` and `seven_hit` give both directions. Lean writes $g/11=g-2(c+r+t)$ under the equality.

## Sharpness and limitations

At $p=1630671121$, $g=16093$ the starting row has $(r,t,c)=(383,6891,41)$, $u=25332$, $v=174562771$. Here $41\nmid gu^2$, so even changing the index with the original ordered pair cannot give a direct hit. The first six multiples of $g$ miss both direct and lifted tests. The seventh succeeds with $(R,T,C)=(64755,71263,10241)$. Lean's `example_seven` checks the starting data, the direct miss there and the seventh success. The prime, initial offsets and other misses are checked separately below.

The example can be found by solving $RT=2156b^2+1$ with $R,T>44b$ and both 3 modulo 4, then testing primes $p=308bk-R$. Here $b=1463,k=3619$. In fact every prime $p\ge1630671121$ congruent to this example modulo $27036240=4g\operatorname{lcm}(1,\ldots,7)$ has exactly the same seven rows. Their least residues and quotients depend only on the respective congruences. The progression is reduced and its modulus is divisible by 840, so Dirichlet supplies infinitely many such primes. The four offset exclusions below apply to the specific example. No failure of the complete Type II test is assumed or established.

```python
from sympy import divisors, isprime
from math import gcd, lcm

p, g = 1630671121, 16093
period = 4*g*lcm(*range(1, 8))
assert isprime(p) and p%840 == 121 and period == 27036240
assert gcd(p, period) == 1 and (g*25332**2)%41
for q in (3, 7, 11, 15):
    x = (p+q)//4
    assert all((x+d)%q and (4*d+1)%q for d in divisors(x*x))
for m in range(1, 8):
    G = m*g
    R = (-p)%(4*G)
    T = pow(R, -1, 4*G)
    C = (R*T-1)//(4*G)
    hits = [a for a in divisors(G) if a == C or
            (C < a <= G//11 and ((a-C)%R == 0 or (a-C)%T == 0))]
    assert hits == ([10241] if m == 7 else [])
```

## Source comparison

Checked December 12, 2026 UTC. [Dahan's factor reciprocity](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3207-L3227) concerns the Type I sign. [Pasky's inverse memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md#L94-L105) uses related symbol transfers. I also checked [Newton](https://doi.org/10.5281/zenodo.23760689), [Wang's actual-divisor Lean source](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/blob/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d/lean4/ErdosStraus/ActualDivisorCauchyDavenport.lean), [Hughes's fixed shifts](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and a [finite covering notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). These are contextual comparisons. The result above uses elementary inequalities and the project's sign lemma.
