# Review of the two progression indices

I independently checked [GIndex.lean](../../ESC/GIndex.lean), SHA-256 prefix `aabfb1778729`. **All five public implications pass.** A fresh Lean run of `index`, `pair_iff`, `marked`, `lower` and `positive` used only `propext`, `Classical.choice` and `Quot.sound`. The small finite classification uses kernel reduction.

## Index identity

[Inverse data](../../ESC/Inverse.lean) give $0<x,y<4\ell$ and $xy=4\ell c+1$. With $t=y+4\ell j$ this implies $tx=4\ell(c+xj)+1$. If $ts=4\ell ba^2+1$, then $t$ is a unit modulo $4\ell$ and $s\equiv x\pmod{4\ell}$. Positivity and the strict upper bound on $x$ give $s=x+4\ell i$ for a unique nonnegative $i$. Substituting gives $a^2b=c+xj+ti$. Conversely this equality recovers the product. The equivalence to the pair condition uses the exact factorization $pt+1=4\ell bkq$ and $a\mid k$. It cannot be inferred from a residue condition on $b$ divorced from this factorization.

For the ordered case [GWindow](GWindow.md) gives $s\ge t+4a$, so $i<j$ would force $s<4\ell j<t$. Replacing $i$ by $j$ gives the stated lower bound. For a further paper restriction, $s-t$ is divisible by $4a$, hence $\ell(i-j)\equiv(y-x)/4\pmod a$. When $a$ is even the congruence holds modulo $2a$ by the stronger gap in the GWindow review. For the four small marks $\ell$ is a unit in either modulus. Thus the least allowed nonnegative residue of $i-j$ can be added to $j$ in the lower bound. This does not force existence.

## Finite check

If $i=0$ then $j=0$. Hence $19\le t=y<x<4\ell\le76$ and both coordinates are 3 modulo 4. The two 15-element ranges starting at 19 suffice. I recomputed the cases using the unique modular inverse instead of testing all coordinate pairs.

```python
from math import gcd
survivors = []
for L in (11,13,17,19):
    for t in range(19,4*L,4):
        if gcd(t,4*L) != 1:
            continue
        x = pow(t,-1,4*L)
        if x <= t:
            continue
        c = (x*t-1)//(4*L)
        if any((t+1)%(4*a)==0 and c%(a*a)==0 for a in (2,3)):
            survivors.append((L,t,x,c))
assert survivors == [(13,31,47,28)]
```

The divisibility alternatives cover $a=6$ since the conditions for 6 imply those for 2. In the lone case $p\equiv-47\equiv5\pmod{13}$, so $13\mid p+8$. The Mordell conditions give $3\mid p+8$ and hence $39\mid p+8$. Since $2\mid10^2$ this gives the [dual test](../../ESC/Transfer.lean) at $(10,2)$. The window inequality gives $p>31(31+23)=1674$, sufficient for $3\cdot10^2\le\lfloor p/4\rfloor$. This contradicts failure of Type II.

## Boundary control

The next prime mark already admits local data at zero indices. Take $p=21917809$, $\ell=23$, $q=503963$, $t=y=55$, $x=s=87$, $c=52$, $k=a=2$, $b=13$. Both $p,q$ are prime and $\ell$ is the least quadratic nonresidue at $p$, by trial division and Euler's criterion. Then $pt+1=1205479496=4\ell bkq$, $a+q=55\cdot9163$, $p+x=4\ell\cdot238238$, and $xt=4\ell\cdot52+1$. Thus $a^2b=c$ with $i=j=0$, even with $s\ge t+4a$. The four fixed offsets $3,7,11,15$ have divisor residues in $pX_t$ equal respectively to $\{1\}$, $\{1,2,4\}$, $\{1,3,4,5,9\}$, $\{1,2,4,8\}$, containing no opposite pairs. The dual test succeeds at $(21,21)$ since $83\mid p+84$. This example is outside `Core`. Extending `positive` to 23 would require additional exclusions.
