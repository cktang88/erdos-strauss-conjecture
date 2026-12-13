# Review of the norm support parity test

I recompiled [NormParity.lean](../../ESC/NormParity.lean) at SHA-256 prefix `14a9501a60d0` and checked all ten public theorems. Each axiom report listed only `propext`, `Classical.choice` and `Quot.sound`. I reproduced all six examples in the [companion note](../NormParity.md) and checked the pinned links. No correctness issue found.

## Check of the reduction

Write $m=4qu$ and $N=p^2+mu$. For every divisor passing the filter, $A=(s+p)/(4u)$ is integral. Two such divisors give equal classes modulo $m$ precisely when their $A$ values agree modulo $q$. This cancels $4u$ from an integer divisibility relation, so it also works for $q\mid u$. The card equality proof checks both directions. It counts distinct classes, even if different divisors yield the same label.

The complement $w=N/s$ passes the filter because $p$ is invertible modulo $4u$. With $B=(w+p)/(4u)$ the identity $4uAB=p(A+B)+qu$ gives $(4uA-p)B=pA\bmod q$. Since $4uA-p=s$ divides $N$ and $\gcd(q,N)=1$, the partner is unique. The reciprocal map is an involution. The reciprocity step excluding $s\equiv p\bmod q$ uses oddness of $s$, the Jacobi sign and $p\equiv1\bmod4$. It works for composite $p$. Prime $q$ then permits only the zero fixed point. Deleting it when present leaves even cardinality.

## Adversarial checks

Independently enumerating divisors by trial division, I tested $5\le p\le1000$ with $p\equiv1\bmod4$, $q\in\{3,7,11,19,23\}$, $u\in\{1,\ldots,12,q,2q,q^2\}$ under the stated sign and coprimality conditions. All 6,736 triples passed the class-count equality, partner equation, exclusion and parity test. There were 3,692 composite inputs $p$, 1,709 triples with $q\mid u$, and 421 hits including 54 with $q\mid u$.

At $(569,11,11)$ the filtered divisors $3,355,927,109695$ give labels $\{1,2,9,10\}$. The target is absent. Simply reducing the divisors modulo 11 would give one class and the wrong parity. At $(1889,11,11)$ there are four filtered divisors but only three labels $\{0,1,10\}$. The target has witnesses 47 and 76035. Even with prime $p>4qu$, one cannot substitute the count of filtered divisors for the count of represented classes. The remaining obligation is to force odd support somewhere.

## A composite extension on paper

Suppose $q$ is odd and every prime dividing $q$ divides $u$. With $p$ positive and coprime to $4qu$, the same pairing works over the residue ring since $s$ is a unit. At a fixed point $q\mid A(4uA-2p)$. Now $4uA-2p$ is a unit modulo each prime dividing $q$, so $q\mid A$. This case requires no character condition.

More generally retain the sign and mod-4 hypotheses in the note, and write $q=\ell^e B$ where $\ell$ is prime, $\ell\nmid Bu$, $\ell^e\equiv3\bmod4$ and every prime of $B$ divides $u$. Then $B\mid A$ at a fixed point. If $q\nmid A$, the prime $\ell$ divides $4uA-2p$ and hence $s\equiv p\bmod\ell$. At each prime dividing $B$, $s\equiv-p$. Consequently $(s/q)=(p/q)(-1/B)=-1$ as $B\equiv1\bmod4$. But the norm congruence gives $(q/s)=-1$ and reciprocity gives $(s/q)=1$, a contradiction. This sufficient condition still yields the parity equivalence. It does not imply existence or cover arbitrary composites, as the note's $q=55,u=1$ example shows.
