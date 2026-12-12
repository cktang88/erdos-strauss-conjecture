# Independent review of the first-product exchange

**December 12, 2026 UTC.** I found no gap in [FirstExchange.lean](../../ESC/FirstExchange.lean) or the theorem `miss_131041` in [FirstMiss.lean](../../ESC/FirstMiss.lean). I rebuilt both and checked all six declarations from a fresh Lean 4.36.0 import. Each used only `propext`, `Classical.choice`, and `Quot.sound`. The reviewed source prefixes were `95e97b80e74d` and `29e2b4da252b`. I suggested the offset swap during the review. The author supplied its Lean proof. I wrote the additional certificate `hit_241921`, so my verification of that particular theorem is a self-check.

## What forces the cofactor

Write $n=u+a$, $m=4ua$, $p-1=4ank$, $ap+u=sv$, $m\mid s+p$. An independent derivation starts by dividing the linear form by $n$:

$$
ap+u=n(1+4a^2k),\qquad 1+4a^2k=p-mk.
$$

If $n\mid v$, put $v=nz$. Then $sz=p-mk\equiv-s\pmod m$, so $z\equiv-1\pmod m$ whenever $\gcd(s,m)=1$. This is `exchange_of_divisor`. The stronger coprimality $\gcd(s,mn)=1$ in `forced_exchange` supplies $n\mid v$ by cancellation. Primality is unnecessary in both arguments.

The two hypotheses really differ. With $(p,u,a,s,v)=(1069,2,1,51,21)$, the divisor $s$ shares 3 with $u+a$, yet $3\mid v$ and $z=7$ works modulo 8. Conversely, at $(20161,11,1,123,164)$, $48\mid p-1$ and $44\mid s+p$ but $12\nmid v$. There is **no** divisor of $p+11=2^2\cdot3\cdot41^2$ congruent to 43 modulo 44. This rules out simply discarding both coprimality with $u+a$ and divisibility of $v$.

In the [factorial progression](../../ESC/FirstPair.lean) the factor $4(q+1)$ divides $H$ since $(q+1)/2\le q-1$ and $8\mid840$. Also $s=H-1$ is coprime to $H$ and $q$. This proves the exact premises of `forced_exchange` at $(q,1)$. The resulting divisor gives Type II there, so the progression cannot furnish a prime failing the complete short Type II test. This conclusion depends on the specified construction of $H$ and $s$. The bare assertion that $q$ is the least nondivisor does not include those conditions.

## The asymmetric offset test

When $a=1$, $p\equiv1$ and $u\equiv3\pmod4$, the congruence $4u\mid s+p$ makes $s$ odd. Thus $s\mid p+u$ gives $4s\mid p+u$. The second requirement after swapping is $u\mid p+s$, immediate from the original one. In particular $s$ divides $x=(p+u)/4$, and $p,s$ are divisors of $px$ with sum divisible by $u$. The divisor-pair criterion yields `AtOffset p u` even without primality. This proves that a third-residual prime cannot use $(11,1)$. No exclusion of $(1,11)$ follows from this argument.

## Two indistinguishable residue lists with different answers

I checked the contrast below by enumeration, then supplied the Lean certificate for $241921$.

| $p$ | $M=(p-1)/4$ | Factorization of $11p+1$ | Product 11 | Fixed Type II at $i=6$ |
|---:|---:|---|---|---|
| 131041 | 32760 | $2^2\cdot3\cdot120121$ | fails | $r=9$ |
| 241921 | 60480 | $2^2\cdot3\cdot211\cdot1051$ | succeeds | $r=4$ |

The difference $110880$ is $4\operatorname{lcm}(1,\ldots,11)$. Thus the primes have identical residues modulo **every** $4m$ through $m=11$. Both miss every positive offset through 19 and both have 11 as the least positive integer failing to divide $M$. In both cases $-p\equiv35\pmod{44}$.

* At $131041$, the divisors of $11p+1$ represent only $1,2,3,4,6,12$ modulo 44. I also checked the other form $p+11=2^2\cdot3\cdot67\cdot163$. The [first-product review](FirstPair.md) gives the same conclusion. The pair $(1,44)$ works with $s=255$.
* At $241921$, $s=211$ divides $11p+1$ and $s+p=44\cdot5503$. No divisor of this linear form is $-1$ modulo 44. Thus even at the first nondividing product, an isolated Type I success is possible in this orientation. The full Type II search succeeds elsewhere.

This pair of primes disproves prediction from the specified small residues and the five failures alone. It does not test a conditional rule assuming failure of `QuickII`.

For an independent reproduction, the following uses the full factor-pair equation for the early offsets. The test on the two linear forms has no upper bound on the candidate divisor.

```python
from sympy import divisors, isprime

for p in (131041, 241921):
    assert isprime(p)
    assert all((p-131041) % (4*m) == 0 for m in range(1, 12))
    assert next(m for m in range(1, 12) if (p//4) % m) == 11
    for t in (3, 7, 11, 15, 19):
        b = p*((p+t)//4)
        assert all((d+b) % t for d in divisors(b*b))
    assert all((d+p) % 44 for d in divisors(p+11))
    D = divisors(11*p+1)
    assert all((d+1) % 44 for d in D)
    assert [d for d in D if (d+p) % 44 == 0] == ([] if p == 131041 else [211])
```

## Source comparison

The refresh used arXiv and GitHub histories. [Dahan's cofactor argument](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L338-L353) uses $u\mid6$ and $u+a$ odd to constrain prime-factor residues. The local exchange divides out $u+a$ in the integers, which also works when that sum is even. [Adeel-19U's congruence certificates](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/ErdosStraus/Congruence.lean) give sufficient families. The counterexample above concerns prediction of a particular pair from a particular list of moduli. It does not address the validity of the broader modular certificates.
