# Independent review of CarryPrime

**Pass.** I reran Lean on the source (SHA-256 prefix 9fe471aa4fc1) with axiom queries for transport, cost, long_bound, excluded, neither and control. All six report only propext, Classical.choice and Quot.sound. The note (63138e493271) distinguishes the subsequent paper argument and the second numerical check.

With $L=p+4q$ the reflected cost implies $p\le 2a+1$ when $s=aL$, hence $2s\ge(p-1)(p+4q)>p^2$. The opposing length bound legitimately multiplies its two lower bounds in the contradiction case, where $3s-p^2>0$. Both quotients are positive and $3\bmod4$. The direct exclusion uses $s<p$ explicitly. Neither exclusion requires prime $p$ or prime $q$. This only rules out transport of a **whole** starting value at fixed $q$ in the indicated one-copy tests.

## Complementary factors

The paper extension checks out. At prime $p$, $p\nmid s$ is even automatic. For a reflected hit with $s=pS$, coprimality forces $W=pV$, and $p\nmid r$ follows from $s\mid4qr+1$. Thus $r\mid V^2$. Now $S+1=4qV$, $qr\mid(qV)^2$ and $S\mid4qr+1$ contradict [FreeRow.no_one](../../ESC/FreeRow.lean). Direct hits are already short.

For $st=p^2+4qE$, $D=C(E)$ divides both $E$ and $W$, so cancellation of $-p$ modulo $4qD$ is legal. This gives $D\mid U=(p+t)/(4q)$. Since $\gcd(t,4qE)=1$ by the product identity and $p\nmid qE$, the exact identity
$$
4qE(4qU^2/E+1)=t(s+t+2p)
$$
proves the reflected test at $t$. In the direct case $sz=p+4qE$, $z<(p+p^2/q)/3<p^2+4q$. If $z=bL$, the stated divisibility $E\mid(b-h)^2$ follows from $E\mid W^2$ and $\gcd(s,E)=1$. The bounds on both $h,b$ imply $|b-h|<\sqrt E$ even at $h=0$. Thus $b=h$ and $b(s-4q)=1$ contradicts $s\equiv3\bmod4$. These extensions are paper checks only.

## Controls

Independent trial division through the integer square root confirms primality of $p,q,p+4q,p^2+4q$ in each row. Euler's criterion gives character $-1$ for $q$ and both forms. I checked the supplied $W,s,r,E$, the complementary reflected hits below and $\gcd(st,(p+4q)(p^2+4q))=1$.

| $p$ | $q$ | Least positive nonresidue | $t$ | $U$ | $U^2/E$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1009 | 43 | 11 | 44399 | 264 | 3872 |
| 146161 | 13 | 13 | 1942094399 | 37350780 | 155008974067600 |

Only the second control tests a least nonresidue. Neither control requires that all earlier solution branches fail.
