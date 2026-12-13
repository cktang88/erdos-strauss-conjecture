# Adversarial review of the divisor product test

December 12, 2026 Chicago. [Lean module](../../ESC/Mixing.lean) at SHA-256 prefix `e9bdef9be690`, [note](../Mixing.md) at `987e626bf690`. **Passed.** An independent compile and axiom check on all eight public theorems used only subsets of `propext`, `Classical.choice`, `Quot.sound`. The trigonometric example checks out. There is a quantitative obstruction to relying on the sufficient defect inequality alone.

## Scope and controls

* For $pt+1=4qm$ with positive $t$, all divisors of $m$ are units modulo $t$. In the reverse construction $D=de$, $m=ev$, the subtraction $4e(d+qv)-pt=4de+1$ gives the target sum. Canceling the gcd of $d,v$ preserves the congruence because that gcd divides $m$, and makes the two factors jointly divide $m$. Thus the need for product divisibility in the [negative-prime test](../Negative.md) is respected. The elementary witness in the note does not impose the extra character fields of that test.
* I independently compared existence of $D\mid m^2$, ordered products $de$ for $d,e\mid m$ and pairs with $uv\mid m$. The checks agreed for 20,315 choices obtained from primes $2\le p<300$, odd $1\le t<160$ with $4\mid pt+1$ and every $q\mid (pt+1)/4$. At $p=534601,t=175,q=13$, $m=2\cdot11\cdot53\cdot1543$ gives four ordered product hits, including $(11,33946)$. The full $qm$ has 26 divisor residues among 120 units.
* At $p=14449,t=75,q=11$, the two ordered product hits are $(2239,24629)$ and its reversal, giving score 80. To check the phase calculation, modulo 25 the element 11 has order 5, while modulo 3 it is $-1$. The element $-1$ modulo 25 has order two and so is outside that order-five subgroup. This gives the independent sign and order-ten parameters with multiplicity two. For each $a=\cos(j\pi/5)$ with $j=1,2$, the two negative contributions together have magnitude $4a(1-a)^2+4a(1-a^2)=8(a-a^2)$ before multiplicity four. The real endpoints contribute zero negative mass. Thus the total is $32(\sqrt5/2-3/4)=16\sqrt5-24$. An independent numerical evaluation over the 40 characters obtained from generators 2 modulo 3 and 2 modulo 25 gave $11.77708764$.

## A necessary concentration for the sufficient test

This is an additional paper calculation. Put $A(g)=\#\{(d,e):d,e\mid m,\ d\equiv ge\pmod t\}$ and $c_\chi=\Re\chi(-q)$. Since $4qm\equiv1$, the real phase is $b_\chi=c_\chi|L_\chi|^2$ by complementing divisors. For every character, $0\le(1-c_\chi)/2\le1$. Orthogonality applied to $c_\chi$ and $c_\chi^2=(1+\Re\chi(q^2))/2$ gives
$$
\sum_\chi\max(0,-b_\chi)
\ \ge\ \sum_\chi -b_\chi(1-c_\chi)/2
\ =\ \frac{\varphi(t)}4\left(A(1)+A(q^2)-2A(-q)\right).
$$
Consequently the sufficient strict defect test requires
$$A(-q)>\tfrac12(A(1)+A(q^2))-2\tau(m)^2/\varphi(t).$$
Since $A(1)\ge\tau(m)$, this can demand many representations just to certify one. The exact score criterion does not incur this loss.

Take $p=1201,q=31,t=159,m=1540$. The prime 31 has negative character. The three counts are $24,12,6$ and $\varphi(159)=104$. The product test succeeds, for instance $4\cdot(4\cdot308)+1=31\cdot159$. Nevertheless the defect is at least $624>576=\tau(1540)^2$. This is a genuine hit that the sufficient test cannot certify at these parameters.

```python
from sympy import divisors, legendre_symbol, totient
p, q, t, m = 1201, 31, 159, 1540
assert p*t+1 == 4*q*m and legendre_symbol(q, p) == -1
D = divisors(m)
def A(g):
    return sum((d-g*e)%t == 0 for d in D for e in D)
assert (A(1), A(q*q), A(-q)) == (24, 12, 6)
assert totient(t)*(A(1)+A(q*q)-2*A(-q)) == 4*624 > 4*len(D)**2
```
