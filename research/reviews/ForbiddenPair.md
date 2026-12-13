# Referee check of the same-label exclusions

**Pass.** I replayed [ForbiddenPair.lean](../../ESC/ForbiddenPair.lean) at SHA-256 prefix `0e2155d381d3` against the [note](../ForbiddenPair.md) at prefix `0b3f74a2b114`. The theorem **same_label** uses only `propext` and `Quot.sound`. The other two theorems additionally use `Classical.choice`.

## Scope

The hypothesis $4d\mid s+p$ gives $s=4h-1$ with $h>0$, and $d\mid h+M$. Thus replacing $h$ by $-M$ is legitimate modulo $d$ even for prime powers. The square test for **this** $d$ is exact. Another divisor of $h^2$ could still give a transfer.

In **quick**, the second alternative uses $h^2=rd$ to switch from $s\mid4dp+1$ to $s\mid p+4r$. The transfer to a short fixed row does not assume $h$ is short. In **exclude**, $4\mid g$ allows $d=g/4$ and the original divisibility by $4g$ is more than needed. If $4\nmid g$ and $g\mid4M$, the only potentially missing factor is a single 2, supplied by $2\mid M$. Thus $g\mid M$, giving the ordinary linear test in either orientation.

For a determinant-one match both labels are positive because the products $(4da-p)b=pa+1$ and $(4db-p)a=pb+1$ are positive. Each gives a separate application of the second alternative. When $a=1$, the identity $(4cd-p)b=p+c$ instead uses the first alternative. These are applications of the Lean result on paper.

## Independent check at 4561

Trial factorization confirmed primality and $4561\bmod840=361$. The remainders are 25 and 18, giving determinant $2124-1475-648=1$. The quotients sum to $126+77=203$, so $4d=204$. I enumerated the divisors of the following integers, testing both residues in the indicated modulus.

| Integer | Factorization | Modulus | Divisors in class $-p$ | Divisors in class $-1$ |
|---:|---|---:|---|---|
| 164197 | $11^2\cdot23\cdot59$ | 144 | 2783 | none |
| 269100 | $2^2\cdot3^2\cdot5^2\cdot13\cdot23$ | 236 | 7475 | none |
| 4597 | prime | 144 | none | none |

Indeed $1140\equiv6\bmod9$, $9\mid1140^2$, and $4561+4\cdot53824=79\cdot2783$ with $9\cdot53824=696^2$. This verifies that the label 2783 transfers despite both stated linear misses.

## Mixed coefficients have a strong additional restriction

The following is on paper. Let $a,c>1$ be coprime, $p=4M+1$, $s=4h-1>0$, $4ac\mid s+p$ and $s\mid ap+c$. If a dual transfer at this $s$ exists, then
$$
ac\mid M \quad\text{or}\quad 4s<ac\max(a,c).
$$
In particular when $4s\ge ac\max(a,c)$, a transfer at this label is equivalent to $ac\mid M$. For $\max(a,c)\le4$ the equivalence holds without the size hypothesis.

Indeed $\gcd(a,s)=1$, so the test at a divisor $r\mid h^2$ is $4ar\equiv c\bmod s$. Reduce $r/h=x/y$. Then $xy\mid h$ since $y\mid h$ and $x\mid h$ separately and they are coprime. Put $h=kxy$, $r=kx^2$. Since $4h\equiv1\bmod s$ and $y$ is invertible, the exact congruence becomes
$$s\mid ax-cy.$$
If $ax=cy$, reduction gives $(x,y)=(c,a)$, so $ac\mid h$. This is equivalent to $ac\mid M$ since $ac\mid h+M$. Conversely in this case $r=hc/a$ works.

If $ax>cy$, then $ax\ge4kxy-1+cy>4kxy$ since $c>1$. Hence $a>4ky$. Multiplying the congruence by $4ky$ gives $s\mid a-4kcy^2$, a nonzero difference because $c\nmid a$. Both $a$ and $4kcy^2$ are strictly below $ca^2/4$. Thus $4s<ca^2$. For $cy>ax$ exchange the two sides to obtain $c>4kx$ and $4s<ac^2$.

For example $p=2521$, $(a,c,b,d)=(3,4,329,53)$ gives $s=23$, $h=6$ and $g=ac=12$. Here $g\mid p-1$ and $g\mid4M^2$, yet $g\nmid M$. There is no divisor $r\mid36$ satisfying $23\mid2521+4r$. This disproves automatic transfer at that label upon replacing the unit parameter $g$ by the mixed product. It places no restriction on transfers elsewhere at the same prime.
