# Independent review of changes at multiples

December 12, 2026 UTC. [Lean](../../ESC/Change.lean), SHA-256 prefix `697202db07bd` · [Argument](../Change.md), `3c9954dc38d2`.

**The bound seven and the criterion at seven are correct.** All eight public theorems compiled with only `propext`, `Classical.choice` and `Quot.sound`. The multiplier bound concerns changes to both least residues at a multiple of the starting index. The starting index can miss. The result has no analogous claim for arbitrary index changes.

## Logic and bounds

The implication in `of_changed` has the right direction. If both least residues change, the lifted or unlifted factors $s,e$ reduce to $r,t$ modulo $4g$. Each of $s,e$ is then strictly above $4g$. For arbitrary multipliers it would be unsafe to reverse this argument because a lift itself may push an unchanged least residue over the threshold. At seven the derived bounds put the actual factors below the new modulus, making this distinction harmless.

Writing $mg=ad$ gives $4mga+1=se\ge(4g+1)^2$, hence $ma\ge4g+2$ and $m^2>4d$. The [Type I sign](../../ESC/Remaining.lean) applies with $s+p$ divisible by $4d$. The Mordell characters rule out $1,\ldots,10$ and $12$. Therefore $m\ge7$, with $d=11$ forced at equality. For smaller multipliers either $s=r$ or $e=t$. The former gives $m\mid u$. In the latter case $pt+1$ is divisible by $4mg$, using $se\equiv1$ and $s\equiv-p$ at that modulus. This gives $m\mid v$.

For $m=7$, the product is $(196/11)g^2+1$, smaller than $8g(4g+1)$. Both factors lie in $(4g,8g)$ and must be exactly $r+4g,t+4g$. The first divisibility requires $7\mid u+1$. Comparing products gives $c+r+t+4g=49g/11$. Conversely the equation $11(c+r+t)=5g$ forces $11\mid g$ and gives the direct quotient $7g/11$. The divisibility and positivity of $u+1$ give $u\ge6$ and hence $p>20g$. Thus the new row is eligible without a separate cutoff assumption.

## Sharpness

I ran the published snippet. For an independent check at $p=1630671121$, $g=16093$, I factored $4Ga+1$ at every $G=mg$ and every $a\mid G$. The following loop includes every lift without using the least residues or the upper bound on $a$.

```python
from sympy import divisors

p, g = 1630671121, 16093
for m in range(1, 8):
    G = m*g
    hits = []
    for a in divisors(G):
        n = 4*G*a+1
        for s in divisors(n):
            if (p+s) % (4*G) == 0:
                hits.append((s, n//s, a, G//a))
    assert hits == ([(64755, 71263, 10241, 11)] if m == 7 else [])
```

The example has $\gcd(uv,30)=6$, so the separate coprimality shortcut alone would not explain the first six misses. The finite check does. I also checked $v=174562771$, the period $27036240$ and coprimality of the prime to the period. A prime in that progression preserves all seven residue tests by reduction modulo $4mg$ for each $m\le7$. The initial offset failures were checked only at the displayed input.

The arXiv and GitHub refresh included [Dahan's factor reciprocity](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex), [the fixed-shift Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and [an experimental notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). The proof above uses the local Type I sign and elementary inequalities.
