# Independent review of the linked-offset cutoffs

**Pass.** I replayed [Periods.lean](../../ESC/Periods.lean) (SHA-256 prefix `08dce92a8d35`) with axiom checks on `gap`, `multiplier`, `small`, `cofactor` and `small7`. Each uses only `propext`, `Classical.choice` and `Quot.sound`. [The note](../Periods.md) (`0f7edae6a872`) keeps the external result separate. The cutoffs concern `HitAt`. One must still justify passing from arbitrary opposite divisors to such a hit.

* The square comparison follows from $p>3t$ and $2t+w\le t^2$. The multiplier cutoffs are close at the endpoints. The exact margins $2500t-49\cdot44(t+w)$ at $(t,w)=(19,3),(44,7)$ are 68 and 44. The cofactor deduction keeps the shifted offset and uses $pj\le rh$. At $d=11,s=t+4$, reduction modulo 16 forces $t\equiv7\pmod8$ and odd $a$. Thus $v$ is even under $p\equiv1\pmod8$ and $v>a\ge3$ ensures $2r\le v$ for $r\mid v$.
* I recomputed both examples, including primality, Mordell residues, absence of opposite divisors of $p(p+j)/4$ modulo $j=3,7,11,15$, factorizations and absence of a divisor $-1\bmod t$ of $K$. For the largest prime factor of $K$, the margins $tp^2-44(t+w)r^2$ at $w=0,3,7$ are $(1010507,-3218905,-8858121)$ and $(5200986175,850387483,-4950410773)$ respectively.

## External implication

I checked [the field definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L14-L31) and [integer_subspace](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L186-L202) at the pinned revision, without building the external project. On the Laurent polynomial curve use $x=q^u$ and the single form $x^{-1}dx$. Its integral is $\log q$ and both endpoints are algebraic. Take the theorem's finite-place set empty, distinct from the fixed support of the logs. The threshold for integer vectors is $\le\|z\|_\infty^{-\epsilon}$ and the exceptional spaces are proper and rational. On each nonzero space choose a basis for its full integer lattice, restrict the logarithmic form and **choose the other coordinate forms anew**. Independence over the rationals survives by injectivity, and the augmented matrix has independent complex rows. Norm equivalence and finitely many spaces give a positive constant by induction starting in dimension one.

In fact the conditional estimate needs only fixed prime support of the **reduced ratio** $s/t$. Cancellation preserves the valuation differences and their $O(\log p)$ bound. For $r\mid av$ the deficit exceeds $w/(t+w)\ge\min(1/2,3\log(s/t)/8)$ with $w=\min(t,s-t-1)$. For $r\mid d$ it exceeds $344/2500$. This argument supplies no uniform constant for varying support and no hit.

## Additional paper deduction

For Mordell inputs the $+7$ cutoff extends to **all $t\ge19$**. In the $s=t+4$ case, $4da^2=t(t+4)-1\equiv4\pmod8$ forces odd $d$. Apart from $d=11$, already handled by parity, $52(t+3)\ge44(t+7)$ suffices for $r\mid v$. For $r\mid a$ use $22a<p$.

For $r\mid d$ it suffices that $p>8d$. This follows for $a\ge4$ by $2ad<p$, and for $a=3$ by $pt+1\ge12d(t-3)$. For $a=2$, $8\mid pt+1$ forces $t\equiv7\pmod8$. At $t=23$, $v=21$ would force $p\equiv3\pmod7$, excluded in all six classes. Thus $v\ge44$ and $p>8d$. At $t\ge31$ instead use $11pt+11\ge88d(t-2)$, giving $11p>82d$, sufficient since $44\cdot121(t+7)<82^2t$.

The exception at 23 matters if one only assumes $p\equiv1\pmod8$. The tuple $(p,t,a,d,v)=(577,23,2,79,21)$ satisfies all hit conditions, with $s=55$ and $79^{288}\equiv-1\pmod{577}$, but the $+7$ margin at $r=79$ is $-580753$.
