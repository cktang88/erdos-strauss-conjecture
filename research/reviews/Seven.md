# Independent review of the Mordell cutoff

**Pass.** I replayed [Seven.lean](../../ESC/Seven.lean) at SHA-256 prefix 458daca1438b, importing [Periods.lean](../../ESC/Periods.lean) at 2068d0b9c33b. Lean 4.36 reported only propext, Classical.choice and Quot.sound for Seven.multiplier, Seven.small8, Seven.sharp and the publicly accessible Periods.even_last.

The target assumes Mordell residues, a primitive HitAt and $t\ge19$. No primality of $p$ or failure of the early offsets is required. At $a=2$, $8\mid pt+1$ gives $t\equiv7\bmod8$. If $t=23$ and $v=21$, then $23p+1\equiv0\bmod7$ forces $p\equiv3\bmod7$, outside all six classes. Consequently $v\ge44$ by $23\mid v+2$. This restriction matters. The tuple $(p,t,a,d,v)=(577,23,2,79,21)$ satisfies the hit conditions and $p\equiv1\bmod8$, yet the margin $tp^2-44(t+7)79^2$ is $-580753$.

For $s=t+4$, $t(t+4)-1\equiv4\bmod8$ forces odd $d,a$. At $d=11$, reduction modulo 16 gives $t\equiv7\bmod8$. Hence $8\mid44av$, and $v$ is even. Since $v>a\ge3$, even the factor $r=2$ obeys $2r\le v$. Strictness comes from Periods.gap.

## Lean cutoff and sharpness

**The Mordell hypotheses allow $+8$, and $+9$ can fail.** For $r\mid da$ use $8r<p$ or the second branch of Seven.multiplier. The margins $64t-44(t+8)$ at $t=19$ and $82^2t-11^2\cdot44(t+8)$ at $t=31$ are 28 and 808 respectively and grow thereafter.

For $r\mid v$ the modulus checks below exclude $d=13$ at gap 4 and $d=11$ at gap 8. Lean then uses $56(t+3)\ge44(t+8)$ for $d\ge14$ at gap 4, $48(t+7)\ge44(t+8)$ at gap 8 and Periods.gap with $w=8$ at larger gaps.

For the obstruction take $(p,t,a,d,v)=(218761,31,2,29231,29)$ with $r=d$. Trial division checks that $p,d$ are prime. Here $p\bmod840=361$, $d^{109380}\equiv-1\bmod p$, $2ad=116924<p$, $\gcd(a,v)=1$, $pt+1=6781592=4dav$ and $4da^2+1=467697=31\cdot15087$. The margins for $+8$ and $+9$ are 17309093275 and $-20286766609$.

## Paper refinement for primes dividing $v$

In fact every prime $r\mid v$ satisfies the $+11$ cutoff.

* At $s=t+4$, $d=13$ would give $(t+2)^2\equiv5\bmod13$, impossible. Thus $d=11$ and $2r\le v$ as above, or $d\ge15$ by oddness. Use $60(t+3)\ge44(t+11)$.
* At $s=t+8$, $d=11$ would give $(t+4)^2\equiv6\bmod11$, impossible. Also $3\nmid d$ since $t(t+8)$ cannot be 1 modulo 3. Hence $d\ge13$ and $52(t+7)\ge44(t+11)$.
* Otherwise $s\ge t+12$ and Periods.gap applies with $w=11$.

## Extra gain from the offset 15 filter

**Assuming FourthResidual and a primitive HitAt with $t\ge19$, every prime $r$ with $4r\mid pt+1$ satisfies $44(t+11)r^2<tp^2$.** It remains to handle $r\mid d$ as $22a<p$ handles $r\mid a$. For $a\ge5$, $10d<p$ follows from $2ad<p$. For $a=3,4$ use $pt+1\ge4da(t-a)$ and $t\ge19$ to get $10d<p$ again. This suffices since $100t>44(t+11)$.

For $a=2$ the $t=23$ case above has $v\ge44$ and $10d<p$. At $t=31$, $v=29$ would give $31p+1\equiv0\bmod29$, hence $p\equiv14\bmod29$ and $29\mid(p+15)/8$ since $p\equiv1\bmod8$. But $29\bmod15=14$ violates [Confined15](../../ESC/Fifteen.lean). Thus $v\ge60$ and again $10d<p$. The next possible $t$ is 39. For $t\ge39$ use $7pt-53dt\ge(3t-112)d-7>0$ from $v\ge t-2$. The lower bound starts at 48 for $d=11,t=39$. The margin $53^2t-49\cdot44(t+11)$ is 1751 at $t=39$ and grows by 653 per unit of $t$.

These stronger deductions are on paper. They constrain primitive hits and give no lower bound on their number.
