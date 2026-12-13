# Review of the reserved prime equivalence

**Pass.** I inspected [ReservePrime.lean](../../ESC/ReservePrime.lean) at SHA-256 prefix be1d4c7a05c7. The build and replay are separate from this review.

## Scope

In `signs`, $(s,u)=1$ follows from $s+p=4uad$ and $0<s<p$. Multiplying the latter equation by $a$ and substituting $sb=ap+u$ gives $u(4a^2d+1)=s(a+b)$. This supplies the negative character of $d$. Cancelling $\chi(u)$ in the remaining sign identity uses $0<u<p$ and imposes no sign on $u$. The bound on $u$ follows from [ShortPair](../../ESC/PairBound.lean) **before** swapping. The swap preserves $u,d$ and coprimality with $u$ since $(u,ap)=1$. The positive coordinate $k$ after orientation need not satisfy $22uk<p$.

The two exclusions in `reserve` apply [quick_of_divisor](../../ESC/Linear.lean) to the divisor and its complement. They require no upper bound on the divisor. The reverse implication only uses positive $u,k$, $t\mid kp+u$ and the congruence for $t$. The fixed-prime equivalence uses ThirdResidual and QuickII failure. The top-level equivalence further restricts the universal obligation to FourthResidual and Sparse. It does not construct the required divisor.

## A two-factor test for arbitrary $u$ on paper

Write $F=kp+u$, $M=4uk$, $\chi(x)=(x/p)$. Assume the positive coordinate, coprimality and size hypotheses of Target, with $p$ prime congruent to 1 modulo 8. For every odd divisor $m$ of $F$,
$$
\chi(m)=(p/m)=(-uk/m).
$$
Indeed $(m,k)=1$ and $pk^2\equiv-uk\bmod m$. Thus negative prime factors can be classified by the discriminant $-4uk$. Even factors have positive sign. Every divisor $t\equiv-p\bmod M$ is odd and satisfies
$$
\chi(t)=(-uk/t)=-(uk/p)=-\chi(u)
$$
by sign transfer since $t\equiv3\bmod4$. It follows that $\chi(F/t)=-1$ even for a long offset. The reserve is therefore automatic after the divisor is found.

Before finding $t$, distinguish two cases. If $\chi(u)=-1$, even the existence of a negative prime somewhere in $F$ is automatic. If $\chi(u)=1$, require **two** negative factors with multiplicity. More precisely, the divisor test is equivalent in this latter case to finding ordered negative primes $l,r$ and
$$
lr\mid F,\qquad x\mid F/(lr),\qquad x\equiv-p l^{-1}\pmod M.
$$
Take $l\mid t,r\mid F/t$, then $x=t/l$. Conversely $t=lx$ works and retains $r$ outside. The inverse exists because $(F,uk)=1$ and $l$ is odd. Equal primes require two copies. With exactly two negative factors, both allocations reduce the search to the same remaining integer with exclusively positive prime factors.

## Independent example check

At $p=8803369$, I enumerated $s=3,7,\ldots,151$, $1\le u\le3$ dividing $K=(p+s)/4$, and $a\mid K/u$ coprime to $u$ with $s\mid pa+u$. The sole result was $(151,1,488,4510)$ in the order $(s,u,a,d)$. This checks the first offset in the [stated family](../SeedSmall.md). For $k=28450623$,
$$
kp+1=2^3\cdot37\cdot61\cdot13871363123.
$$
Euler's criterion gives positive character for $2,37,k$ and negative for the last two primes. Taking $l=13871363123,r=61,x=37$ gives $t=513240435551$, $F/t=488$, $(t+p)/(4k)=4510$. The exclusion remainders modulo $4k$ are $8803368$ and $19647255$. This is an example of Target, with no need for residual hypotheses.
