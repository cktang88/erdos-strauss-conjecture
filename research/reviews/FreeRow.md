# Referee report on unrestricted rows

**Pass.** I replayed [FreeRow.lean](../../ESC/FreeRow.lean) at SHA-256 prefix `4d2ffa65aff9` and checked all twelve public theorems with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` occur.

## Singular cases in solve

If $p\mid s$, the proof writes $s=pt$, $X=ph$ with $t+1=4h$. In either divisibility test the original $E$ is forced to have a factor $p$. Write $E=pF$. Then $F\mid ph^2$. The two alternatives $F\mid h^2$ or $F=pD$ with $D\mid h^2$ exhaust the possibilities even when $p\mid h$.

* For $t\mid1+4F$, the first alternative would give a reciprocal mark at input 1, impossible by $t+1=4abd$ and $t\mid a+b$. In the second alternative set $C=h^2/D$. The product $4C(1+4pD)=4C+p(t+1)^2$ proves $t\mid p+4C$.
* For $t\mid p+4F$ the first alternative already gives the dual divisor test. The second gives $t\mid p(1+4D)$. If $p\nmid t$, cancellation is valid and gives the same input-1 contradiction. Otherwise $t=pm$ gives $m\mid1+4D$ with $pm+1=4h$, precisely the reciprocal condition. No coprimality with $m$ is assumed.

The bound $p>4$ used to remove the factor 4 follows from primality and $p\equiv1\bmod4$. In the diagonal theorem $q=p$, $s=p(4W-1)$ and dividing the quadratic test by $p$ gives exactly the dual test. The equivalence to QuickII uses $3\mid M$.

## Independent interpretation away from the diagonal

For any odd prime $p$ and positive $q$ with $p\nmid q$, **At $p,q$ is equivalent to representing $4q/p$ by three positive unit fractions**, even if the witness is required to satisfy $p\mid W$. This paper argument also tests the singular branches.

Take $s=4qW-p$, $B=pW$, $D\mid W^2$, $s\mid p^2+4qD$. Then $s>0$ and $s$ is coprime to $4q$. The identity
$$
4q(B+D)=ps+(p^2+4qD)
$$
gives $s\mid B+D$. Write $C=W^2/D$. Now $B+p^2C\equiv B-4qDC=-sW\equiv0\bmod s$. Since $D(p^2C)=B^2$, the denominators
$$
W,\quad (B+D)/s,\quad (B+p^2C)/s
$$
represent $4q/p$.

Conversely, clearing denominators forces one denominator $W$ divisible by $p$. Write $W=pw$, $s=pt$ with $t=4qw-1$. If the other two denominators are $y,z$, then $t/W=1/y+1/z$. The positive factors $A=ty-W$ and $C=tz-W$ satisfy $AC=W^2$. By swapping take $p\mid C$. Then $D=pA$ divides $W^2$ and $B+D=sy$, giving the desired test by the displayed identity.

I checked these three examples for $(p,q)=(2521,11)$ by exact rational arithmetic.

| $W$ | $D$ | $s$ | Remaining denominators |
|---:|---:|---:|---:|
| 68 | 16 | 471 | 364, 3899987 |
| 5042 | 10084 | 219327 | 58, 73109 |
| 3899987 | 1836722449 | 171596907 | 68, 364 |

They respectively exhibit $p\nmid s$, $p\parallel s$ and $p^2\parallel s$. At $p=q=13$, $W=D=2$, $s=91$ gives a successful At witness but $4q/p=4$ is impossible. The off-diagonal condition is essential.

Consequently [the least-prime certificate](../LeastSupplier.md) rules out At at $(196081,11)$ and $(120121,19)$, **including singular witnesses**. Both still admit a two-copy solution. This leaves `FreeRow.Hit` with variable prime intact.
