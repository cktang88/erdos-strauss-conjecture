# Referee check of the residual marked divisor

**Pass.** I replayed [ResidualMark.lean](../../ESC/ResidualMark.lean) at SHA-256 prefix `7041f6c7240f`. The ten theorems including `exact` and `conjecture_iff` report only subsets of `propext`, `Classical.choice` and `Quot.sound`. The reflection and its consequences below are paper arguments.

## Both implications

Write $p=4M+1$, $X=M+j$, $s=4j-1$, $T(\rho)=\rho/\gcd(\rho,M^2)$. The two [marks](../Minimum.md) $s\mid j+\rho$ and $s\mid4\rho+1$ are equivalent since $s$ is odd and $4(j+\rho)=s+4\rho+1$. The condition $\rho\mid X^2$ gives the canonical split
$$
\rho=a^2d,\qquad X=uad,\qquad (a,u)=1
$$
by reducing $X/\rho=u/a$. In particular $\rho\mid 2X$ holds exactly when $a\mid2$. The positive cofactor $m=(4\rho+1)/s$ is 3 modulo 4. The identity $pm+1=4da(um-a)$ forces $v=um-a>0$, so $a+v=um$.

If the input is a Mordell prime, [Exchange.exact](../../ESC/Exchange.lean) supplies a direct hit or a short mark from any solution. The absence of Signed rules out $a=1,2$ by [Hinge.exact](../../ESC/Hinge.lean). It likewise rules out $v=1,2$ by symmetry. Thus $a^2\mid\rho$ with $a\ge3$, a genuine repeated prime in the mark. The sign of $d$ gives the sign of $\rho$ and all factors removed in $T$ have positive sign. [UniqueMark](../UniqueMark.md) gives uniqueness at each fixed $\rho$, without asserting a unique successful divisor. These extra constraints are automatic once the mark is found.

Conversely the existence part of Need gives a mark and hence a solution by [Marked.attain](../../ESC/Minimum.lean) and the route identity. This direction does not use the character, uniqueness, or failure of Signed. Incoming and Signed are independently sufficient under the indicated prime hypotheses. This establishes the exact logical reduction without proving the universal residual obligation.

## Reflection forces a square outside $p-1$

There is a precise gain if the search allows the longer orientation. Since $a$ is coprime to both $m$ and $u$, we have $(a,v)=1$. Also $(u,v)=1$. Reflect the split by taking
$$
\sigma=v^2d,\qquad k=udv-M,\qquad (4k-1)m=4\sigma+1 .
$$
Indeed $4duvm=4dv(a+v)=pm+1+4dv^2$. This gives $k>0$ and a mark of $\sigma$ at $k$. For the original orientation,
$$
(4j-1)m=4da^2+1,\qquad pm=4dav-1 .
$$
Thus $j\le M$ iff $a<v$. Equality of the two factors is impossible by coprimality and $m\mid a+v$. Exactly one orientation is short.

By [Hinge.pair_sign](../../ESC/Hinge.lean), $J(av,p)=-1$. Since $pm+1=4dav$, we also have $J(d,p)=-1$. Orient the pair with $J(a,p)=-1$, dropping the shortness requirement if needed. Then for some prime $q\mid a$ of negative sign, $q\nmid p-1$ by reciprocity and the supplement at 2. Consequently
$$
\gcd(T(\rho),T(\sigma))=T(d),\qquad
v_q(T(\rho))-v_q(T(\sigma))=2v_q(a).
$$
The gcd identity follows prime by prime from $\gcd(\rho,\sigma)=d$ by subtracting $2v_\ell(M)$ from each exponent with a floor of zero. Thus the two minima share a negative prime factor from $T(d)$ and one minimum contains an **additional square** of a negative prime outside $p-1$. The primes may coincide. This refines the [two negative occurrences](../Encounter.md) by tracking the exact gap in the two least targets.

Equivalently under the two exclusions one may seek a single mark with arbitrary $j>0$ whose reduced denominator $a$ has negative sign. Such a mark is sufficient even beyond the short range by `decode` and [Hinge.source](../../ESC/Hinge.lean) followed by the seed solution. For a finite restriction one can still require the reflected index to be short when $j>M$. This orientation supplies a necessary prime-power pattern for the pair. It gives no method yet to choose $q$ with the required congruence.

## Countercheck on keeping the short orientation

Take $p=1009$, $M=252$, $j=92$, $\rho=1376$. Then $(a,d,u,m,v)=(4,86,1,15,11)$, $X=344$, $s=367$ and $sm=5505=4\rho+1$. The reduced denominator has positive sign and $\rho\nmid2X$, yet $T(\rho)=86$ is squarefree. The reflected $k=694>M$ gives $\sigma=10406$ and $T(\sigma)=5203=43\cdot11^2$. Both 43 and 11 are negative at 1009. Thus insisting that this short mark itself has the additional square in its minimum would be invalid. This example tests a single mark, without the global exclusions.
