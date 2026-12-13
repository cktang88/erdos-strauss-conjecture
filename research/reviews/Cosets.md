# Review of coset capacity and its limits

**No gap found** in [cosets.py](../../scripts/cosets.py), SHA-256 prefix `9b2c7c2d1ae0`. These are finite calculations and a paper argument. Neither input satisfies the full remaining hypotheses. Both have a Type II solution at index five via $25\mid5^2$ and $19\mid p+4\cdot25$.

## Why the finite search covers all permitted subgroups

Let $S$ be the divisor support of $K=(pt+1)/4$ in the units modulo $t$. A strict excess on a coset $C$ means
$$
|S\cap C|+|(-S)\cap C|>|C|.
$$
Partitioning $C$ into cosets of any smaller subgroup preserves strict excess on at least one part. If the subgroup has order divisible by an odd prime, use that prime order. Otherwise, a nontrivial 2-group with no involution except $-1$ either equals $\{1,-1\}$ or contains an element of order four with square $-1$. The latter is impossible since $t\equiv3\pmod4$ has a prime factor 3 modulo 4. This leaves an involution different from $-1$ for every other nontrivial 2-group. The excluded subgroups $\{1\}$ and $\{1,-1\}$ would merely test for an opposite pair directly.

For the resulting prime order $r$, $C$ and $-C$ are disjoint, so the sum is at most $|S|$, justifying $r<|S|$. Strict excess gives some $x\in C\cap S\cap(-S)$. Its double contribution alone is at most $r$. Thus $C$ contains a second element $y$ of $S\cup(-S)$, necessarily distinct from both $x$ and $-x$. The ratio $y/x$ generates the whole prime-order subgroup. Restricting to these ratios loses no strict certificate. A reserved factor $q\mid K$ cannot improve the test because divisors of $K/q$ and their multiples by $q$ are both divisors of $K$.

## Independent reproduction

I factored every $K$ independently using trial division through 149, Miller–Rabin with bases $2,3,5,7,11,13,17$ and Pollard rho. All $K$ here are below $6\cdot10^{11}$. I used primitive opposite pairs $a<v$ with $d=K/(av)$ to check the short test $t^2<4da^2$. Conversely every short divisor $D\mid K^2$ yields that pair via $d=\gcd(D,K^2/D)$ and $(D,K^2/D)=(da^2,dv^2)$.

For the subgroup search I generated all $r$th roots of unity locally from primitive roots modulo the odd prime powers dividing $t$, combined them by CRT and deduplicated their generated subgroups. I counted the multiset of canonical representatives $\min_{h\in H}(yh\bmod t)$ for $y=x,-x$ and $x\in S$. This bypasses the ratio search.

| $p$ | Pass size and prime cutoffs | Hit without $-1$ | Short hits | Tested $(t,H)$ after order bound | Offsets with strict excess |
|---:|---:|---:|---:|---:|---|
| 134401 | 2755 | 15 | 7 | 55 | 99 only |
| 2636929 | 55459 | 34 | 13 | 161 | None |

At 99 both $\{1,10\}$ and $\{1,89\}$ work. The support contains 1, 10 and 89. Neither input has an odd-order success on the tested rows. The obstruction at 2636929 covers exactly the rows with $19\le t\equiv3\pmod4$, $11t^2<p^2$, $44z^2<p^2$ for all prime divisors $z$ of $K$, and $-1\notin S$. It gives no exclusion of other ways to force the opposite pair.
