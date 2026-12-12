# The remaining implication

[Remaining.lean](../ESC/Remaining.lean) · [Squarefree.lean](../ESC/Squarefree.lean) · [Least.lean](../ESC/Least.lean) · [Independent review](reviews/Remaining.md)

Let $p=4M+1$ be prime and assume that the offsets 3, 7 and 11 all fail in the [residual classes](Mordell.md). In particular $3\mid M$. The two [Type II searches](Transfer.md) together ask whether for some $1\le i$ with $3i^2\le M$, at least one of these tests succeeds.

| Divisor | Condition |
|---|---|
| $r\mid i^2$ | $4i-1\mid p+4r$ |
| $r\mid (M+i)^2$ | $4i-1\mid M+i+r$ |

This is `QuickII M`. If both tests fail throughout their range, **what forces a Type I hit?** This implication, quantified over all residual primes, is equivalent to Erdős–Straus. It is still open. Neither the reductions nor the finite tests assume the existence of a prime where both tests fail.

## Deriving the target

From [the linear sieve](TypeII.md) we can take $s<p$, $2ua<p$, $sv=ap+u$, and either $s+1=4uad$ or $s+p=4uad$, all variables positive. In the first case put $h=uad$, $r=u^2d$. Then $r\mid h^2$ and $s\mid p+4r$. The transfer theorem gives `QuickII`. We must therefore consider the second case.

In Type I, $u\mid p(a+v)$ and $u<p$ imply $ue=a+v$ for an integer $e$. Substituting gives

$$se=4a^2d+1,\qquad 4avd=pe+1.$$

The constructed denominators are $duv,pdav,dau$. The factor $d$ is common to all three and may be strictly smaller than their gcd.

**Character.** We have $s\equiv3\pmod4$, so $4a^2d\equiv-1\pmod s$ implies $J(d,s)=-1$. Moreover $J(d,4d-1)=1$ since $4d\equiv1\pmod{4d-1}$. Thus multiplying the modulus by $4d-1$ preserves the symbol. The product $s(4d-1)$ is congruent to $p$ modulo $4d$, so Jacobi periodicity gives $J(d,p)=-1$. This argument includes even $d$. Compare [Kastoris, Proposition 2.2](https://doi.org/10.5281/zenodo.24695011), which treats the normalized gcd.

**Small coordinate.** With $m=\min(s,e,ud,ua)$, the product argument in [Elsholtz–Tao, §3](https://arxiv.org/abs/1107.1010) gives the explicit inequality

$$m^5\le se(ud)^2(ua)\le 8a^2d(ud)^2(ua)=(2uad)^3<p^3.$$

This bounds one of four coordinates. It does not show that $d$ itself is small. The authors' parameters $(a,b,c,d,e,f)$ here correspond to $(a,v,u,d,e,s)$. The two-search cutoff above concerns these particular divisor tests and makes no complexity improvement claim over their other algorithms.

**Squarefree reduction.** Factor the common coefficient as $D=k^2d$ with $d$ squarefree. Replace $a$ and $u$ by $ka$ and $ku$. Both $4a^2D$ and $4uaD$ are preserved after substituting the new parameters and $d$. Reapplying the sign argument gives the negative symbol for $d$. With $s<p$ the identity $s+p=4uad$ gives $2ad<p$. Since $x=(s+p)/4$ is a denominator, the early filters imply $s\ge15$.

We are left with just three positive integers $d,a,s$ satisfying

$$
d\text{ squarefree},\quad J(d,p)=-1,\quad 2ad<p,\quad 15\le s<p,
\quad s\mid4a^2d+1,\quad 4ad\mid s+p.
$$

Conversely put $u=(s+p)/(4ad)$. The identity $a(s+p)+u=u(4a^2d+1)$ gives $s\mid ap+u$. Recover $v=(ap+u)/s$ and hence the denominators. Lean proves the local equivalence `tightI_iff_squarefreeHit` and the full equivalence `conjecture_iff_missing`.

## Test of a tempting simplification

At $p=2689$, the least positive nonresidue is $13$. Fixing $d=13$ would imply $52au=s+2689<5378$, hence $au\le103$. The kernel checks the resulting bounded cases and excludes all of them. Nevertheless $(d,a,s)=(26,1,15)$ works, and a Type II witness exists at $i=4$. This refutes prescribing the least nonresidue at **every** residual prime. It leaves the more specific implication conditional on failure of `QuickII` untouched.
