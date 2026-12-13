# Review of the seed and orientation Lean bridges

**Pass.** I checked the logic and numerical inputs of [SeedMatch](../../ESC/SeedMatch.lean) and [NormOrientation](../../ESC/NormOrientation.lean) at SHA-256 prefixes `771ef2169e34` and `5f319130a468`. Build and axiom replay are separate checks.

## Matching

The two cancellations in `extract` require invertibility of $n$ modulo $s$ and of $9n$ modulo $b$. The second linear form gives $9pn\equiv(4+45)E^2\pmod b$. Both congruences match the [signed gcd construction](../SeedIdentity.md) without subtraction in the naturals. In `assemble`, the link gives $b\mid m(p+s)$, so cancellation of $m$ and the coprimality with $4h^2$ justify the complete row. Substitution into the norm leaves $vh^2ms$ modulo $s$.

The formal `force` branch requires $v\mid bh^2$ and $4h^2\mid p+s$. This includes the paper branch $v\mid h$ and avoids the sign calculation by [rerouting](../../ESC/NormReroute.lean). The paper's separate small-$v$ branch with a negative sign and $v\nmid bh^2$ is outside this theorem. In fact $\gcd(b,v)=1$ follows here. A common prime would divide $ms$, hence $s$ by coprimality with $m$, and then $p$ since $b\mid p+s$. This contradicts $0<s<p$. Thus the divisibility in this branch is equivalent to $v\mid h^2$. The matching inputs still require a construction.

## Orientation

The prime hypothesis in `change` allows transferring $r$ from the complement when $r\nmid s$. When $s=rt$, the congruence $r^2\equiv1\pmod{4v}$ gives $sr\equiv t$. The first modulus is preserved in both cases. For `finish`, $K=(p+t)/4$ is divisible by $q$ and by $v$, so $qv\mid K^2$ even with overlap. [Numerator.criterion](../../ESC/Numerator.lean) allows $t\ge p$. This removes the need to shorten the new divisor in the [paper proof](../SeedCharacter.md).

The original $0<s<p$ is retained in `five` and `six` for symbol transfer. The classes $11,19\bmod20$ and $19,23\bmod24$ are exactly those with character one among classes $3\bmod4$. For these specializations the residue constraints on $r$ already preclude any shared prime of $q,v$. The general `force` theorem uses the explicit orientation disjunction and needs no character assumptions. Coverage of larger character groups remains separate.

## Independent arithmetic

I verified primality by trial division, signs by modular exponentiation and the row, norm and seed inputs with integers. For $21079081$ the two gcds are $214,73$. A direct witness for `NormReroute.Route` is $(q,W,v,r)=(73,72189,27,193009323)$, with $73$ a nonresidue. For $30241$ and $171049$ the initial $W$ values are $394$ and $3299$. Both use multiplication by $r$, with the first producing a divisor larger than $p$.

An additional check targets both removal and shared factors. Take $p=277,q=4,v=8,s=187,r=17$. Then $N=76857=187\cdot411$, $32\nmid p+s$ but $32\mid p+sr$. Removing $17$ gives $t=11$ and $K=72$, with $32\mid K^2$ but $32\nmid K$.

The table uses $t$ for the chosen offset and $D$ for the norm multiplier. I checked positivity and $4xyz=p(xy+xz+yz)$ directly in each case.

| $p$ | $t$ | $D$ | $x$ | $y$ | $z$ |
|---|---|---|---|---|---|
| 21079081 | 107 | 1971 | 5269797 | 1038153998304 | 58508735914142076814368 |
| 30241 | 394359 | 110 | 106150 | 8140 | 237546079100 |
| 171049 | 26447 | 78 | 49374 | 319332 | 34575358396644 |
| 277 | 11 | 32 | 72 | 1816 | 1131822 |
