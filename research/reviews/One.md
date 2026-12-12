# Review of the unit quotient and the three cutoffs

December 12, 2026 UTC. [One](../One.md), SHA-256 prefix `96086e09f69b`.

**The three finite tests and the conditional construction check out.** Dickson's conjecture is needed for infinitely many simultaneous prime values. The construction does not show that all Type II searches fail. It forces a hit in this particular Type I family while excluding every hit in the family with any one coordinate bounded in advance.

## Parameter check

I checked [Elsholtz–Tao, Remark 2.5](https://arxiv.org/html/1107.1010v6). Their sextuple becomes $(1,ut-1,u,g,t,r)$, with $g=(rt-1)/4$. Since $r,t\ge3$, one has $rt-1>2r$ and hence $p=u(rt-1)-r>2g$ even when $u=1$. Their condition $rt\equiv1\pmod4$ and $p\equiv1\pmod4$ force $r,t\equiv3\pmod4$.

The function $urt-u-r$ is increasing in each variable for $r,t\ge3$, $u\ge1$. The minimum-coordinate bound follows directly for $m\ge3$ and trivially for $m=1,2$. The $u$ row uses $\gcd(r,u)=1$ since this gcd divides the prime $p$ and $u<p$. At fixed $r$, the test simply recovers $t=(4g+1)/r$. At fixed $t=q$, the factorization $qp+1=(qu-1)(qr-1)$ gives $v=qu-1$ and $qr-1=4g$. Conversely $v\equiv-1\pmod q$ is a unit, so $4gv=qp+1$ gives $4g\equiv-1\pmod q$, even for composite $q$. Thus $u=(v+1)/q$ and $r=(4g+1)/q$ are positive integral parameters.

## Dickson hypothesis

* Once $p\equiv1\pmod{LU}$ and $p\equiv-U\pmod R$, each denominator of the listed forms divides $LU$. For any prime $\ell\ne R$, the integer $(p-1)/(LU)$ varies by step $R$ across the progression. Choose it to vanish modulo $\ell$. Every form then equals 1 modulo $\ell$, including when $\ell$ divides its original denominator.
* At $R$ the numerators reduce to $-U$, $u-U$, $q-U$ or $1-qU$. The inequalities $u,q<U$ and $1<qU<R$ make all of these nonzero. Distinct forms after deduplication cannot be proportional since they agree at $p=1$. This establishes admissibility.
* The forced $T=(p+U+R)/(UR)$ is integral since $R\equiv-1\pmod U$, $p\equiv1\pmod U$ and $p\equiv-U\pmod R$. Modulo 4 the numerator is $U$ and the denominator is $-U$, giving $T\equiv3\pmod4$. The bounded-row exclusions therefore force $T>B$ too.
* For the bounded tests, removing a prime factor $A_u,F_q,H_q$ congruent to 1 preserves the residue of the divisor. This remains valid if the same prime also divides the small cofactor, since the exponent can be split between the two factors. I checked the four lists of divisors of $j^2$ directly against $j+d$ and $4d+1$.

I refreshed the arXiv, GitHub, Lean and notebook searches and checked [Casafranca, §5.1](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L153-L161). His bounded-shift construction motivates the prime forms. The additional forms and congruence at $R$ in [One](../One.md) are needed here to address all three coordinates and ensure existence within the unit-quotient family.

## Independent finite check

[Bello-Hernández, Benito and Fernández, Remark 4.1](https://arxiv.org/html/1010.2035v2) reports the polynomial family through $10^{14}$. Their larger $2\cdot10^{14}$ calculation concerns the equation with their additional method. I independently sieved primes $p\equiv1\pmod4$ below $5\cdot10^7$ and tested divisibility directly, avoiding inverse computations. My loop in integer pseudocode was

```python
for g in range(1, p//2+1):
    r = (-p) % (4*g)
    if 3*r <= 4*g+1 and (4*g+1) % r == 0:
        break
```

Here $r\equiv3\pmod4$ and $t=(4g+1)/r\ge3$ is automatically $3\pmod4$. All 1,500,452 primes passed. The largest first $g$ was 180,657 at $p=35408521$. This is a computational check outside Lean.
