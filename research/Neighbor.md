# A descent for consecutive pairs of denominators

[Lean theorem](../ESC/Neighbor.lean) · [Why the sum matters](LongRemainder.md#how-to-test-a-proposed-choice-of-offset) · [Review](reviews/Quotients.md)

**Theorem.** Let $p\equiv1\bmod8$, $N=K+J+1>p$. For the consecutive pairs $(K,J+1)$ and $(K+1,J)$ set
$$
H=4K(J+1)-pN,\qquad G=4(K+1)J-pN .
$$
If $H,G>0$, they cannot both divide $N$. This holds even with no primality assumption and no restriction on either quotient modulo four.

**Why test this?** When the large denominator increases by one and the small denominator decreases by one, the sum stays fixed. The two remainders have the form above. An integer ratio $N/H\equiv3\bmod4$ supplies a solution by the [long-offset calculation](LongRemainder.md). The descent rules out trying to convert a neighboring integral ratio into a successful one by this move. It does not force any integral ratio. For instance, the diagonal pair at $N=p+1$ has ratio one, so the next pair cannot have an integral ratio either.

## Derivation

Assume both divide $N$ and write $g=\gcd(H,G)$. Then $g\mid N$, $g\mid 4K^2$ by adding $4K^2$ to $H+pN$, and $g\mid8K+4$ by subtracting $G$ from $H+4N$. Consequently $g\mid4$ by the identity
$$
4+2K(8K+4)=4(4K^2)+(8K+4).
$$
Put
$$
H=ga,\quad G=gb,\quad N=gabk,\quad n=N-p,\quad c=4/g,\quad C=nk.
$$
These are positive integers because the least common multiple of $H,G$ divides $N$. Expansion gives
$$
(H+G+4)^2=4HG+16nN,\qquad (a+b+c)^2=4(1+cC)ab.
$$

**Vieta descent.** For fixed $c,C$, choose a positive solution with the least possible larger entry, say $a\ge b$. If $4C>4+c$, then $4Cb^2>4b+c$. Thus the monic polynomial
$$
f(X)=(X+b+c)^2-4(1+cC)bX
$$
has $f(b)<0$ and $f(a)=0$. The other root is a positive integer by the sum and product of the roots. It is strictly less than $b$, contradicting minimality. Hence $4nk\le4+c$. Lean performs this argument by strong induction on the larger entry.

## Three congruences finish the proof

* If $g=4$ then $c=1$ and $n=k=1$. But $N=p+1\equiv2\bmod8$ is not divisible by four.
* If $g=2$ then $c=2$ and $n=k=1$. Thus $ab=(p+1)/2\equiv1\bmod4$, so $a,b$ agree modulo four. Yet $2(a-b)=4(K-J)$ and $K+J=N-1$ is odd.
* If $g=1$ then $c=4$ and $nk\le2$. Here $H,G$ have the parity of $N$, which must be odd since they are coprime. Thus $n$ is even, forcing $n=2,k=1$. We have $ab=p+2\equiv3\bmod4$, impossible since $a-b=4(K-J)$.

The hypothesis on $p$ matters. At $p=5,N=6$ the pairs $(3,3),(4,2)$ give $H=6,G=2$. A method using adjacent denominators for the residual primes must change their sum or work with additional data on a failed test.
