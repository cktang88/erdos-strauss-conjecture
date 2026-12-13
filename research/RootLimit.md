# Only 89 survives the common-modulus test with cofactors dividing 165

[Lean bound](../ESC/RootLimit.lean) · [Search](../scripts/root_limit.py) · [Independent check](reviews/RootLimit.md) · [Two-root transfer](ElevenRescue.md)

Fix $p$ prime, $p>44$, $p\equiv1\bmod4$, $p\equiv1\bmod15$ and $p\bmod11\in\{2,6\}$. Consider a prime $\ell>11$ dividing $p^2+44$. We ask whether **one** dual index $h$ with $4h-1=m\ell$, $m\mid165$, can handle both possible roots at $\ell$, using only the supplied congruences at $m$.

There is just one successful tuple up to interchanging the witnesses.

| $m$ | $\ell$ | $p\bmod11$ | $h$ | $r,s\mid h^2$ | $-4r,-4s\bmod\ell$ |
|---|---|---|---|---|---|
| 55 | 89 | 6 | 1224 | 81, 93636 | 32, 57 |

[ElevenRescue.neutral89](../ESC/ElevenRescue.lean) proves this tuple works. **Lean proves a finite bound for every possible tuple.** The uniqueness claim uses a Python enumeration and an independent sieve. This extends the original check at $\ell<5000$ to all primes $\ell>11$. Varying $m$ between the roots or using additional congruences changes the problem.

## Why the search terminates

For $c>0$, assume $4h=m\ell+1$, $r,s\mid h^2$, $\ell\mid r+s$ and $16rs\equiv c\bmod\ell$. These are the opposite-root conditions for $p^2+c$. Write $r=ag$, $s=bg$, with $a,b$ coprime, swapping if necessary so $a\le b$. Then $h^2=gHab$ for some positive integer $H$. Since $\ell$ is prime to $h$, we have $\ell\mid a+b$ and $2b\ge\ell$. Moreover
$$
g\equiv16h^2g=16rsH\equiv cH\pmod\ell.
$$
If $g=cH$ then $rs=ch^2$. Otherwise $\max(g,cH)\ge\ell$. Put $e=4a\min(g,cH)$. This represents $4r\bmod\ell$, so $\ell\mid e^2+c$. Also
$$
e\ell^2\le 8abgcH=8ch^2,\qquad 2e\le c(m+1)^2.
$$
Here $e$ is either $4i$ or $4ci$ with $i\mid h^2$, since $ag$ and $aH$ both divide $h^2$. [RootLimit.alternative](../ESC/RootLimit.lean) proves the disjunction. The proof may take either small representative when both work.

At $c=44$ the exceptional identity forces $44\mid r,s$, by cancelling $s$ or $r$ from the identity using $s,r\mid h^2$. Hence $11\mid h$ and $m\ell\equiv-1\bmod11$. By [NormEleven.residues](../ESC/NormEleven.lean), $\ell$ is a nonzero square modulo 11. The divisors of 165 are all squares or zero there. This is impossible. For general $m$ with the two lifts $m\mid p+4r,p+4s$, the exceptional identity also implies $p^2\equiv44\bmod m$. The [review](reviews/RootLimit.md) gives more conditions on this remaining case.

## Reproduction

Run `python3 -B scripts/root_limit.py` with SymPy. For each positive multiple of four $e\le22\cdot166^2=606232$, factor $e^2+44$. For every prime factor $\ell>11$ and $m\mid165$ check the bound for that $m$, integrality of $h$ and the two alternatives for $i$. These necessary conditions leave 47 pairs, the largest prime being 2253739. Now inspect all divisors $r$ of $h^2$, enforcing
$$
(4r)^2\equiv-44\bmod\ell,\qquad 4r\equiv-p\bmod m.
$$
Two distinct root residues are necessary and sufficient. The original proof still needs a way to handle arbitrary factor labels, including one specific root when the other root need never arise.
