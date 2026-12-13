# Referee check of the prescribed-prime obstruction

**Pass.** I checked the [paper argument](../LeastSupplier.md) at SHA-256 prefix `eddf524c0473` and reran [least_supplier.py](../../scripts/least_supplier.py) at prefix `88f48c01e41c` with assertions enabled. An independent enumeration by marked divisors reproduced all three masks, including the long orientations. No primality or GRH assumption beyond the stated input conditions is needed.

## Reconstruction and edge cases

Write $g$ for the three-way gcd. In a solution the prime $p$ divides at least one denominator by reduction of the cleared equation. If it divides all three the resulting unit fractions sum to 4, which is impossible. Order the two denominators of matching divisibility by their reduced ratio $a:b$. Coprimality gives $\gcd(ab,a+b)=1$.

* In the direct case, $(4D-p)hab=D(a+b)$ implies $ab\mid D$. Then $D=abd$ and $(4D-p)h=d(a+b)$ imply $d\mid h$ since $p\nmid D$. Writing $h=cd$ gives $g=d\gcd(ab,pc)=d$. The bound $3D\le p+1$ from $4D-p\le a+b\le ab+1$ implies $2D<p$ for $p>3$, so both direct orientations are short.
* For $D=pU$, the other denominators $ha,hb$ are prime to $p$. Thus $p\mid4U-1$ and $ab\mid U$ from $(4U-1)hab=pU(a+b)$. Again $h=cd$ since $m=(4U-1)/p$ is coprime to $d=U/(ab)$. Here $g=d\gcd(pab,c)=d$. In the reverse construction $p\mid c$ would force all denominators divisible by $p$, already excluded. This checks the divisibility pattern even if a putative long row were to involve a multiple of $p$.

Conversely, in a direct row the cancellation from $s\mid X+\rho$ to $s\mid a+u$ uses $ad\mid X$ and $\gcd(s,X)=1$. In a reflected row there is no corresponding shortness assumption. The product $pm+1=4da(um-a)$ proves $b=um-a>0$, and $m$ is coprime to $a$. Thus $\gcd(a,b)=1$. The [reflection proof](../ReflectMark.md) independently verifies this change of orientation, including the one-copy and two-copy tests in Lean.

For either type, at one orientation $\rho=a^2d$, $X^2/\rho=u^2d$. One copy requires $q\mid\gcd(\rho,X^2/\rho)=d$. Two copies require $q\mid a$ or $q^2\mid d$. After both orientations the second test becomes $q\mid ab$ or $q^2\mid d$. Since $q\ne p$, $v_q(D)=v_q(ab)+v_q(d)$. This proves the exact condition in terms of $D,g$, including the case $q\mid g$ and $q\mid ab$ simultaneously. Dividing all denominators by $q$ in the one-copy case and multiplying back is reversible and preserves the $p$-divisibility pattern.

## Independent enumeration

For $1\le j\le M$ I generated divisors of $(M+j)^2$ by a sieve of prime factors. I tested both modular marks directly, without imposing $q\mid M+j$ in advance. The reduced ratio gives $a,d,u$ as above. For direct marks I used $b=u$ and $c=(a+b)/s$. For reflected marks I used $m=(4\rho+1)/s$, $c=u$, $b=mc-a$. I reconstructed and deduplicated the sorted triples and verified the cleared equation and gcd. For reflected marks I also tested the second orientation $X'=bcd$, $\rho'=b^2d$ separately. This last step matters even if the short row is prime to $q$.

| $p$ | Least $q$ | Direct triples | Reflected triples | Triples for $4q/p$ | Two-copy direct rows | Two-copy reflected short / long |
|---:|---:|---:|---:|---:|---:|:---:|
| 2521 | 11 | 3 | 6 | 2 | 0 | 0 / 0 |
| 120121 | 19 | 20 | 38 | 0 | 1 | 1 / 1 |
| 196081 | 11 | 37 | 71 | 0 | 0 | 3 / 4 |

The script's independent product-factor enumeration returned the same 9, 58 and 108 triples for $4/p$. Its restriction to factors at most $B$ is exhaustive by $y\le z$ and positivity of both factors. For $2521$ the two scaled triples giving $44/p$ split one per branch. The three displayed short hits of the script at $196081$ agree exactly, and $(4459,91,115)$ gives the stated denominators with gcd $91$. A long hit at the same input has $(W,r,s)=(291275356,1805134744955888,12815919583)$. At $120121$ both tests at $(1581,31,35)$ succeed and a long reflected hit has $(32812,853112,2373591)$.

The check rules out a universal exponent choice for this least-prime strategy. It leaves the disjunction open and says nothing adverse about choosing a different prime.
