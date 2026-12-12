# When the first eligible product fails

[Open implication](Pointwise.md) · [Reduction](../ESC/Reverse.lean) · [Constructions](../ESC/FirstPair.lean) · [Checks](../scripts/split_probe.py)

Let $p=4M+1$ be prime, $3\mid M$. Write $q$ for the least positive integer that does not divide $M$. The [short pair](../ESC/PairBound.lean) must have $ua\ge q$. At equality, coprimality forces $(u,a)=(q,1)$ or $(1,q)$. Otherwise $u$ and $a$ both divide $M$ and so does their product.

## What full Type II failure forces

Suppose $q=4j-1$. Then $0<j<q$, so $M=jk$ for some $k$. Write $T=1+qk=p-k$. Under failure of the complete Type II test, [first_iff](../ESC/Reverse.lean) proves the following equivalence for each $s$. A positive coprime pair of product $q$ satisfies $s\mid ap+u$ and $4q\mid s+p$ exactly when

$$
s=et,\qquad e\mid j,\quad t\mid T,\quad 1<t<T,\quad
t\not\equiv1\pmod q,\quad 4q\mid et+p.
$$

The bounds $19\le s<p$ and $22q<p$ can be imposed separately. The proof needs no primality of $q$.

* For $(q,1)$ put $x=M+j$. Since $s$ is odd and divides $p+q=4x$, it divides $x$. Also $j\mid x$. Thus $r=sj$ divides $x^2$. The identity $4(x+r)=(s+p)+q(s+1)$ gives $q\mid x+r$. This is a fixed Type II hit at $j$.
* For $(1,q)$ the odd $s$ divides $qp+1=4jT$. Split it as $s=et$. If $t\equiv1\pmod q$, take $r=ej\mid j^2$. Then $p+4r\equiv p+e\equiv p+s\equiv0\pmod q$, a dual hit at $j$. This excludes both $1$ and $T$. Conversely any such $et$ is a valid divisor for $(1,q)$.

Thus a prime $T$ leaves **no** first-product option in this case. There is no proof that the hypotheses prohibit such a $T$. The fixed and dual implications work for *every* $j\mid M$ even when $4j-1$ is not the least missing product. Minimality is used for the two orientations and to supply $j\mid M$.

## Two controls for the claim

The primes 131041 and 241921 differ by 110880, a multiple of $4m$ for every $1\le m\le11$. Both miss offsets $3,7,11,15,19$ and have least missing product 11. [Lean](../ESC/FirstMiss.lean) checks opposite outcomes.

| Prime | Test at 11 | A successful $(u,a,s)$ | Fixed Type II $(j,r)$ |
|---|---|---|---|
| 131041 | Neither linear form has a divisor congruent to 35 modulo 44 | $(1,44,255)$ | $(6,9)$ |
| 241921 | $211\mid 11p+1$ and $44\mid211+p$ | $(1,11,211)$ | $(6,4)$ |

In the second example $11p+1$ has no divisor congruent to $-1$ modulo 44. This distinguishes failure of Type II at a given pair from failure everywhere. The common congruences and five offset tests cannot by themselves decide the outcome at product 11.

In the other direction, [first_product](../ESC/FirstPair.lean) realizes **each prime** $q>7$ as the least product in a successful short pair at arbitrarily large primes $p\equiv1\pmod{840}$. Choose $H$ equal to $840(q-1)!$ or twice that number so $q\nmid H(H-1)$. Put $s=H-1$, $R=1+H(q(H-2)-1)$. Then

$$
R+s=Hq(H-2),\qquad R+q=s(qs-1).
$$

Dirichlet supplies arbitrarily large primes in the reduced class $R$ modulo $Hqs$. Every positive $m<q$ divides $M$, but $q\nmid M$, and $(q,1,s)$ works. The construction also excludes all Type II linear divisors and Type I coefficients $d$ below $q$. The first [review](reviews/FirstPair.md) exposed a limitation. Since $4(q+1)\mid H$, the same primes **always pass Type II** at $(q,1)$ by [progression_quick](../ESC/FirstExchange.lean). See the [independent exchange check](reviews/FirstExchange.md). This construction cannot supply a surviving prime.

## A second test using factors of M

Whenever $a(u+a)\mid M$, write $D=u+a$, $M=aDk$, $T=1+4a^2k$. Then $ap+u=DT$ and $p=T+4uak$. [Split](../ESC/Split.lean) proves that divisors $e\mid D$ and $y\mid T$ with $4ua\mid e+y$ give a solution directly. Take $t=T/y$ and $s=et$. Indeed $s+p=t(e+y)+4uak$. For prime $p$ and $0<s<p$, any success at the specified pair also admits such a split since $t\mid s$ is coprime to $4ua$.

Under full Type II failure $e,t,y$ must all exceed one and $4ua\le D+y$. For $e=1$ the divisor $y$ gives Type II. For $t=1$ we get $s\mid u+a$ and hence opposite residues at the original offset. For $y=1$ the sum is too small. At 9601, $u=9,a=1,e=5,t=y=31$ works with no Type II divisor on this pair. Type II succeeds elsewhere. The [review](reviews/Split.md) gives a canonical choice and a stronger exclusion.

## How much remains

Run `python3 scripts/split_probe.py`. The sample contains all 1,732 primes below $10^7$ surviving the four initial offsets. **Every one has a Type II hit somewhere.** These experiments measure the limits of weaker hypotheses.

* Of the 330 with least missing product $3\pmod4$, neither Type II row succeeds at the particular $j=(q+1)/4$. Both original forms together give exactly the same set of divisors as the reduced test. There are 50 hits, 115 misses with $T$ prime, and 165 misses with $T$ composite.
* Across all 1,732, imposing $a(u+a)\mid M$ gives no short pair at 245 primes. Another 203 admit only splits with a variable equal to one. At 343, nontrivial splits exist but each has a same-pair Type II divisor. The remaining 941 have at least one nontrivial split without that same-pair divisor.

These figures argue against concentrating on one product. The next question concerns **all** complementary divisors $jk=M$. They produce the two simultaneous factors $M+j=j(k+1)$ and $(4j-1)p+1=4j(p-k)$ with $(k+1)+(p-k)=p+1$. The [follow-up experiment](Remainder.md) found simultaneous misses of these tests and led to the two remainder rules.
