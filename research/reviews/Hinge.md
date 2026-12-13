# Independent review of the unscaled divisor test

[Hinge.lean](../../ESC/Hinge.lean) at SHA-256 prefix 863909dd7a17 passes. I recompiled the eight public theorems. All used only propext, Classical.choice and Quot.sound or a subset.

## Both directions

Let $P=pm+1=AB$, $p\equiv1\bmod8$, $m\equiv3\bmod4$ and $m\mid A+2$. Then $m\mid2B+1$ by multiplying by $B$. If both factors are even, take $(a,d,b)=(A/2,B/2,1)$ and cancel 2 modulo $m$. If $8\mid P$ and one factor is odd, the other contains the entire power of 2. For $8\mid A$ take $(2B,A/8,1)$, using the reflected congruence. For $8\mid B$ take $(A,B/8,2)$.

Conversely $P=4dab$ and $m\mid a+b$ give $(ab/m)=(-b^2/m)=-1$ because $b$ is a unit modulo $m$. Since $4ab\mid P$, the checked sign lemma transports this sign to $p$. When $b=1$ take $A=2a$, and when $b=2$ take $A=a$. In both cases $(2/p)=1$ gives the required sign. The equivalence needs no prime hypothesis. The solution step uses primality separately. Indeed normalizing any opposite pair gives $Lg=pm$ with $m\mid g$. Thus the nonsquare $L$ divides the prime $p$, forcing $L=p$ and $g=m$.

## An equivalent elementary filter

For each candidate individually, write $A=2^e C$ with $C$ odd. Since $4\mid P$ and $C\mid P$, we have $4C\mid P$. The same transport lemma gives $(C/p)=(C/m)$. Therefore, on paper,
$$
(A/p)=(-2/m)(2/m)^e.
$$
For $m\equiv7\bmod8$ this is always negative. For $m\equiv3\bmod8$ it is $(-1)^e$, and $v_2(P)=2$. Thus **the required negative sign is exactly $m\equiv7\bmod8$ or $A\equiv2\bmod4$**. Equivalently one may check the even split when $m\equiv3\bmod8$.

## Attempts to falsify the test

I independently enumerated both $b$ values and all $a\mid P/(4b)$ when integral. I compared existence against the signed test on all divisors of $P$ for $p=1,9,\ldots,1593$ and $2521,7561,12721$, with $m=3,7,\ldots,247$. All 12,586 comparisons agreed, including composite inputs.

* At $p=2521,m=15$, $P=37816$. The only candidates are $A=58,163$, both negative. The even split $58\cdot652$ gives $(29,326,1)$ and $163\cdot232$ gives $(163,29,2)$. Both happen to divide $P/4$.
* At $p=7561,m=11$, $P=174\cdot478$. The sole candidate $174$ gives $(87,239,1)$ but does **not** divide $P/4$. Scaling the entire product first would lose this hit.
* At $p=2521,m=27$, $A=52,187,5236$ are the only candidates and all have positive sign. Neither small size works. Dropping the sign loses the equivalence.
* At $p=7561,m=215$, only $(213,954,2)$ works. At $p=7561,m=39$, $A=15520,B=19$ tests the reflected branch and gives $(38,1940,1)$.
* Weakening $p\equiv1\bmod8$ to $p\equiv1\bmod4$ fails at $p=5,m=3$. Both small sizes occur, but the three candidates $1,4,16$ all have positive sign.

These tests concern a fixed offset and the two indicated sizes. Absence of a candidate there does not rule out larger opposite pairs or solutions at another offset.
