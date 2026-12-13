# Independent check of the two forms modulo 56

**Pass, on paper.** Take a Mordell prime with $p\equiv9,25\bmod56$ and $F=14p+1$ or $p+14$. A hit here means just a divisor of $F$ congruent to $-1$ or $-p$ modulo 56. Let $B=27$ when $27\mid F$, or $B=15$ when $p\equiv1\bmod5$, and $Z=F/B$. In the latter case $p\equiv1\bmod3$ ensures $15\mid F$.

For units modulo 56, the negative classes of $(-14/x)$ are
$$
11,17,29,31,33,37,41,43,47,51,53,55.
$$
Each divisor of $B$ has positive character. The value of the character on $F$ is also positive, although individual prime factors of $F$ can have negative character. Every divisor of $F$ can be written $dx$ with $d\mid B$, $x\mid Z$, even with common primes. Passing to a complement makes the target set $C=\{-1,-p,-F,-F/p\}$, entirely negative. For each negative class $x$, I tested $dx\notin C$ for all $d\in\{1,3,9,27\}$ or $\{1,3,5,15\}$. At 27 there are no surviving classes in any row.

| $p\bmod56$ | $F$ | $C$ | Survivors $A$ at 15 |
|---|---|---|---|
|9|$14p+1$|17,41,47,55|29|
|25|$14p+1$|31,33,41,55|43|
|9|$p+14$|33,41,47,55|17,31|
|25|$p+14$|17,31,41,55|33,47|

No hit is equivalent to every negative divisor of $Z$ lying in $A$. Purely positive support always works. Otherwise take one negative prime factor. Multiplication by each positive prime factor must keep it in $A$. The possible ratios are 1 for singletons and 1 or 15 for the pairs. Each singleton squares to 1. For either pair, every product of three members, repetitions allowed, is 41 or 55. Since $Z$ has positive character, the paired case requires exactly two negative factors counted with multiplicity. Conversely, 15 interchanges the pair and $15^2\equiv1$. These support conditions suffice for every negative divisor.

## Joint controls

The two exceptional cases can coexist. I independently enumerated all divisors of both full forms at these primes and obtained no hit.

| $p$ | $(14p+1)/15$ | $(p+14)/15$ | Fixed Type II witness $(s,K,R)$ |
|---|---|---|---|
|14544721|$197\cdot68909$|$31^2\cdot1009$|$(3,3636181,17)$|
|4415401|$211\cdot19531$|$47\cdot6263$|$(11,1103853,129)$|

Here $4K=p+s$, $R\mid K^2$ and $s\mid K+R$. Thus the examples do not survive complete QuickII exclusion. Mixed negative classes in the second form also occur. At $p=2410081,4454881$ respectively the quotients are $31\cdot71\cdot73$ and $47\cdot71\cdot89$. At $p=39769$, $14p+1=27\cdot17\cdot1213$ and the divisor 3639 hits. I compared the support test with full divisor enumeration for both forms and each applicable $B$ over Mordell primes below five million in the indicated classes, with no discrepancies.

One joint implication at $B=15$ is available. If $p\equiv-1\bmod13$, then 13 divides both quotients. Its class is positive and outside $\{1,15\}$. Hence under joint failure both quotients have entirely positive support. Similarly a further factor 3 or 5 on either quotient forces that individual support to be positive.
