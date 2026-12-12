# Review of the two root conditions

**December 12, 2026 UTC.** I checked [Leaves.lean](../../ESC/Leaves.lean), SHA-256 prefix `2d8f51f174f9`. **No gap found.** Lean checked all ten public results with only `propext`, `Classical.choice` and `Quot.sound`. The final theorem is an equivalence with the open proposition `Remaining`. None of this assumes that an input satisfying `Core` exists.

## Hypotheses and order

The initial variable $s$ is the fixed offset, and $t$ in `linked` is the reciprocal offset. The variable called $t$ in `Root` always denotes the shorter of the two. In particular the cutoff $19\le s$ is available for the fixed offset in the forward construction. It cannot be imposed on the shorter reciprocal offset by simply sorting the pair.

Starting with [a short pair](../../ESC/PairBound.lean), write $sv=ap+u$ and $s+p=4uad$. Here $d>0$. If $a=1$ the first unit-quotient test applies because $u<p$, $s\mid p+u$ and $4u\mid p+s$. Since $0<s<p$ and $p$ is prime, $\gcd(s,u)=1$. Multiplying by $u$ and using $s(a+v)=u(4a^2d+1)$ then gives the integral partner $t=(4da^2+1)/s$. In particular $t\equiv3\pmod4$. The sign argument applies to $d$ even if $d$ is composite. We have $d\ge11$ by the Mordell symbols, and
$$4ad\le4uad=p+s<2p.$$
Also $pt+1=(p+s)t-4da^2$ is divisible by $4da$.

A diagonal pair would have a negative prime factor of $d$ dividing both affine numerators, hence a [Type II solution](../../ESC/DistinctRows.lean). This excludes equality before taking the smaller factor $w$. The strict inequality $w^2<st=4da^2+1$ gives $w^2\le4da^2$. Conversely this last weak inequality ensures the partner is strictly larger, since the product is one more. The partner is unique by positivity of $w$. The bound $dw^2\le(2ad)^2<p^2$ is strict at the final step.

Both sufficient directions require only $p>0$ besides their own witnesses. In the reciprocal case `Link.Edge.shared` cancels $t$ modulo $4da$ using $st\equiv1$, thereby recovering $4da\mid p+s$. The proof via `Inverse.reduce` and `Inverse.solve` needs no upper bound on the recovered, larger offset. It is valid even when this partner exceeds the original forward cutoff. The definitions of the two sufficient conditions do not assert mutual exclusion across different witnesses.

## Logical dependencies

The equivalence `exact` uses [the earlier conversion](../../ESC/PairBound.lean) at `ThirdResidual`, obtained from the fourth filter. The extra `Sparse` field is carried along for the global equivalence. The global proof in the forward direction uses the existing reduction from the conjecture to `Pointwise`, routes the short pair, then excludes `First` by hypothesis. In reverse it constructs `Pointwise` by discharging the unit-quotient and first-root cases directly and invoking `Remaining` only after both fail. The [support inequalities](../../ESC/Focus.lean) are necessary conditions for an insoluble input. They are not assumed sufficient to prove insolubility. No step gives the existence of a root at an arbitrary remaining prime.

## Additional local restriction on the second offset

Under `Core.noOne`, a witness of `Second` with $t<19$ must have **$t=11$ and $a\equiv2,4,7,9\pmod{11}$**. Here is a paper proof.

Write $pt+1=4dav$, $K=dav$ and $st=4da^2+1$. All three factors of $K$ are units modulo $t$. Since $4da(a+v)=t(s+p)$, we have $v\equiv-a\pmod t$. By [the third unit-quotient row](../../ESC/One.lean) no divisor of $K$ can be $-1$ modulo $t$. In particular the divisors $av,d,da,dv$ respectively exclude
$$a^2\equiv1,\qquad 4a^2\equiv1,\qquad 4a\equiv1,\qquad 4a\equiv-1\pmod t.$$
Indeed $d\equiv-(4a^2)^{-1}$, $da\equiv-(4a)^{-1}$ and $dv\equiv(4a)^{-1}$. Testing all unit residues gives the assertion.

```python
from math import gcd
for t in (3,7,11,15):
    allowed = [a for a in range(1,t) if gcd(a,t) == 1
               and a*a % t != 1 and 4*a*a % t != 1
               and 4*a % t not in (1,t-1)]
    assert allowed == ([2,4,7,9] if t == 11 else [])
```

At the four-offset survivor $p=12721$, $d=13,a=9,t=11$ give $v=299,s=383,u=28$. These values satisfy the root conditions and the reciprocal divisibility. The divisors of $K=34983=3^2\cdot13^2\cdot23$ occupy exactly $\{1,2,3,4,6,7,9\}$ modulo 11, so there is no $-1$ at this row. Yet $(g,r,t)=(29,39,3)$ gives a unit hit elsewhere since $39\cdot3=4\cdot29+1$ and $116\mid12721+39$. Thus local avoidance at 11 is possible and the example is outside `Core`.
