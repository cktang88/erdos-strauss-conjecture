# Review of the missing power and shifted direct pairs

[Lean](../../ESC/Reuse.lean) and [note](../Reuse.md) at SHA-256 prefixes dc0ec7139b86 and 4c89a736b55f pass. I recompiled both public declarations. Each uses only propext, Classical.choice and Quot.sound. There is no accompanying script.

## Quantifiers and exchange

For each pair of bounds $B,N$ the constructed prime exceeds $N$. That **same prime** blocks every bounded pair at every positive multiplier $t$ and every $0\le c\le B$. The multiplier may depend on $p$, with no upper bound. The statement does not rule out unbounded replacement factors or a hit at a smaller unrelated row. The starting prime already has a solution.

The progression gives $p\equiv841\bmod1680$, $s\equiv535\bmod1680$. Thus $M=(p-1)/4$ and $j=(s+1)/4$ both have 2-adic valuation one. The ratio $4/1$ needs exactly one more power of 2 in their gcd. With $X=M+j$ and $D=\gcd(M,X/4)$, we have $D\mid j$, $\gcd(16D,s)=1$ and $16D(u+L)=5s+p+4$ in the note's notation. Cancellation recovers the integer second index. The route is valid regardless of any common odd prime powers of $M,j$.

## Exact signed extension on paper

The signed argument works with the strengthened bounds and a prime $v$ as proposed. In fact for $B\ge1$, $s\equiv7\bmod16$, $p+4=sv$,
$$
v>(4B+2)(B+4),\qquad s>2((1+4B)v+4)B+8B,
$$
a bounded repair for **some** $|c|\le B$ exists exactly when
$$
B\ge4,\qquad \exists\,t\mid v,\quad 1\le t\le4B+1,\quad t\equiv9\bmod16.
$$

Indeed $|\delta|\le t(1+4B)$ and $S=ts+\delta\ge ts-4B$. Both signed representatives have absolute value less than $S/2$. Their congruence forces equality. For $\delta<0$, $4t+\delta v<0$ since $t\le4B$. For $\delta>0$, $tx\le(4B+2)\delta B<\delta v$. This leaves $\delta=0$, $t=1-4c$, $x=4y$. From $ts\mid svy$ obtain $t\mid vy$. Since $y\mid J$ and $4J=ts+1$, we have $\gcd(t,y)=1$ and hence $t\mid v$. Also $4\mid J$ forces $ts\equiv15\bmod16$, giving $t\equiv9\bmod16$. Conversely any such divisor gives $c=(1-t)/4$ and the direct pair $(4,1)$. A prime $v>4B+1$ excludes precisely this possibility.

**Adversarial control.** The Lean choice $v=1680B+11$ for nonnegative shifts cannot be reused blindly for signed shifts. At $B=11$, $v=18491=11\cdot41^2$ and $t=41,c=-10$ give the bounded repair throughout the progression. I checked the concrete prime $338803473961$ with $s=18322615$, $j=4580654$, $J=187806804$. It satisfies even the larger size bounds, $4\mid J$ and $4J-1=41s\mid p+4$. This does not contradict either the formal statement or the separately constructed prime-$v$ extension.
