# Orient a trial by character before choosing its seed

Paper deduction, 13 December. Assume $p$ prime, $p\equiv1\pmod{24}$ and failure of QuickII. Write $\chi(x)=(x/p)$. The following test concerns the [three norm trials](../ESC/NormReroute.lean), allowing arbitrary composite multipliers.

## A row with two negative factors

Let $v\in\{1,2,3\}$, $\chi(q)=-1$, $0<s<p$, $s\mid p^2+4qv$ and $p+s=4qW$. Put
$$
t=(p^2+4qv)/s,\qquad k=(p+t)/(4q).
$$
The second quotient is integral since $s\equiv-p\pmod{4q}$ and $p$ is a unit. Expanding gives
$$
tW=pk+v,\quad sk=pW+v,\quad 4qWk=p(W+k)+v.
$$
Thus $\chi(Wk)=-1$. Swap $(s,W)$ and $(t,k)$ if necessary so that $\chi(k)=1$. The original short offset may now be $t$. Both $W$ and $t$ have **negative character**, since $t\equiv4qk\pmod p$.

Normalize when $v>1$ divides $k$. Then $v\mid W$ and replacing $(q,W,k,v)$ by $(qv,W/v,k/v,1)$ preserves both offsets, the norm and the signs. In the remaining mixed case $v>1$, [single and its divisibility proof](../ESC/NormReroute.lean) give $v\mid q$ since $v$ divides neither coordinate. Hence in all cases, using the normalized variables,
$$
(k,v)=1,\qquad t\equiv-p\pmod{4kv},\qquad W\equiv-k-vp^{-1}\pmod{4kv}.
$$
Both coordinates must avoid $4kv\mid p-1$ and $4Wv\mid p-1$ respectively, by the [linear test](../ESC/Linear.lean) on both orientations. In particular neither coordinate can be at most 3, since after reduction the only possible products with $v$ would divide 6.

There is a second unbounded exclusion from the displayed residue of $W$. If
$$
4kv\mid p(k-1)+v
$$
then $W\equiv-1\pmod{4kv}$ is itself a Type II witness on $pk+v$. Apply the same exclusion with $W$ replacing $k$. In particular, for **either** coordinate $b$,

* when $v=2$, exclude every $b\mid p-2$ with $b\equiv7\pmod8$,
* when $v=3$, exclude every $b\mid p-3$ with $b\equiv22\pmod{24}$.

In the first case $p(b-1)+2$ is divisible by $b$ and congruent to $b+1$ modulo 8. The weaker class 3 modulo 4 would fail this test at $p=1009$, $b=19$. In the second case $b$ is even, so check the extra factor of 2. Write $p-3=bc$. Then $p(b-1)+3=b(p-c)$, and $c$ must equal $p$ modulo 12. Here $bc\equiv22\pmod{24}$ and $b\equiv22\pmod{24}$ give $c\equiv1\pmod{12}$ as required.

## Support lost to the small shifts

Every prime in
$$
B=(p+1)(p+2)(2p+1)(p+3)(p+4)(4p+1)(p+8)(8p+1)
$$
has positive character. For $p+1$ the linear test excludes primes 3 modulo 4. Both $p+2$ and $2p+1$ are multiples of 3, so primes 7 modulo 8 work alone and those 5 modulo 8 work after multiplication by 3. For $p+3$ put $X=(p+3)/4\equiv1\pmod3$. Any odd prime $r\equiv2\pmod3$ dividing $X$ gives $3\mid X+r$, a fixed hit at index 1. For the remaining shifts use the [two splitting classes](reviews/SplitPrime.md#what-joint-failure-would-require). Reciprocity now gives the signs via $-1,-2,-3$ respectively, and 2 has positive sign.

Consequently $q$ requires a prime outside $B$, and **$pk+v$ must have at least two negative prime factors outside $B$, counted with multiplicity**, one in each of $t,W$. The one in $t$ cannot divide $q$ because $t\equiv-p\pmod{4q}$. This is an obstruction to constructions using only those eight shifts even if arbitrary powers and rational products are allowed for the seeds. It does not exclude using negative primes dividing differences of their factors.

A direct next test is to factor $pk+v$ for positive-character $k$ outside the two exclusions. Retain divisors $t$ with negative character and the required residue. Setting $q=(p+t)/(4k)$ and $W=(pk+v)/t$ reverses the identities, with $s=4qW-p=(pW+v)/k>0$. The size condition is automatic. The signs force $W\ne k$. If $W<k$ then $s=(pW+v)/k<p$ since $v<p$. If $k<W$ then $t=(pk+v)/W<p$ instead. Existence of such a divisor remains open.

The live [Type II project](https://github.com/mathdiscoveries/erdos-straus-type-ii), [AI Lean](https://github.com/Adeel-19U/erdos-straus-lean) and [notebook](https://github.com/Tne-max/erdos-straus-solver) searches supplied no dependency for this deduction. The arXiv and OpenAlex query endpoints were rate limited.
