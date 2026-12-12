# Independent review of the prime decision procedure

December 12, 2026 UTC. Reviewed [decide_prime.py](../../scripts/decide_prime.py) and [inverse_probe.py](../../scripts/inverse_probe.py) at SHA-256 prefixes `85477afdec90` and `ad3430dfaf60`.

**The two searches together decide each prime input in $O(p)$ word operations and $O(\log p)$ words of working storage.** This is a paper analysis for one call to `decide`, with unit-cost arithmetic including division on $O(\log p)$-bit integers. The [Lean equivalence](../../ESC/InverseMordell.lean) justifies the search criteria. The Python implementation and resource bounds are outside Lean. The cost grows exponentially with the input bit length.

## Cases and returned triples

* Trial division accepts exactly primes. The explicit cases $p=2$ and $p\equiv3\pmod4$ satisfy the identity by substitution.
* For $p\equiv1\pmod4$ outside the six classes, [earlyResidual_iff_no_small_offset](../../ESC/Mordell.lean) forces an offset in $[1,8]$. Its only possible values are 3 and 7. In both cases $x=(p+s)/4<p$ since $p\ge5$. Thus [completes_iff_branch](../../ESC/Completion.lean) applies and `fixed(..., both=True)` must succeed at one of them.
* For a Mordell prime $p=4M+1$, the cutoff in `quick` satisfies $i\le\lfloor\sqrt{\lfloor p/12\rfloor}\rfloor$ iff $3i^2\le M$. The two loops implement [DualAt and FixedAt](../../ESC/Transfer.lean) exactly. At $s=4i-1$, the dual test makes $x=(pi+r)/s$ integral because $4(pi+r)\equiv p+4r\pmod s$. Also $sxi=pi^2+ri$ and $r\mid i^2$, so $r\mid xi$ by $\gcd(s,r)=1$. Hence the returned third denominator $pxi/r$ is integral, and $sx=pi+r$ verifies the equation.
* In the fixed tests, $s=4x-p$, $c\mid x^2$ and $\gcd(s,c)=1$ since $x<p$. For $s\mid x+c$, both $x+c$ and $x+x^2/c$ vanish modulo $s$ after multiplying the latter by $c$. For $s\mid4c+1$, the congruence $p\equiv4x\pmod{s}$ makes $px+p^2c$ and $px+x^2/c$ divisible by $s$. In either case the two last denominators $y,z$ satisfy $(sy-px)(sz-px)=(px)^2$.
* For the inverse scan, all $g=1,\dots,(p-1)/2$ occur consecutively. The running square root advances exactly at squares, including across batch boundaries. The [complementary test](../ComplementLift.md) checks both lift directions. When $r=t$, choosing either ordering still works. The inverse reconstruction is unchanged apart from returning the verified tuple. The public `decide` checks every positive result directly even if Python assertions are disabled.

## Resource bounds

Factoring each $n=i$ or $M+i$ by trial division costs $O(\sqrt p)$ operations. The counter streams every divisor of $n^2$ by allowing each prime exponent from zero through twice its exponent in $n$. It also returns 1 once at $n=1$. The factor list and counter use $O(\log p)$ words. Even charging $O(\log p)$ per divisor, $\tau(n^2)\ll(n^2)^{1/8}$ gives $O(p^{1/4}\log p)=O(\sqrt p)$ work per index. There are $O(\sqrt p)$ indices. The initial prime and early checks fit the same overall bound.

For each batch of at most $B=\lfloor\log_2 p\rfloor+1$ entries, the reverse pass starts with the inverse of the full product modulo $p$. At position $j$ the running value inverts the product through $j$. Multiplication by the prefix before $j$ yields the individual inverse. Multiplication by the entry removes it from the running product. All entries are units and the same argument covers a partial final batch. The one Fermat inversion takes $O(\log p)$ modular operations, giving $O(p)$ operations and $O(\log p)$ words over all batches. The [divisor-bound sum](ComplementLift.md) adds $O(p)$ operations for the split progressions. All intermediates, including the products in the final certificate check, have size polynomial in $p$. The test harness, sample mode and separate table option are outside this streaming bound.

## Checks

I ran both built-in checks. The decision script checked both orders on 9,592 small primes, 383,260 inverse rows and six larger regression primes. The inverse script compared 83,720 lift progressions and reproduced the four-offset sample.

I independently sieved all 22,044 primes below 250,000 and checked both orders by summing rational reciprocals. All 636 Mordell primes in this range passed both branches. For the 303 primes below 2,000 I also compared with a direct search in sorted denominators, iterating $p/4<x\le3p/4$, $x\le y\le2px/(4x-p)$ and solving for positive integral $z\ge y$. I checked rejection of all nonprimes from $-19$ through $14,999$. At $1009$ I simulated failures of each first branch, both failures and an invalid triple to test fallback and validation.

Direct divisor scans matched `square_divisors` for $1\le n\le20,000$. For all primes $p\equiv1\pmod4$ below 11,000, 1,693,766 streamed rows agreed with $t=(-p^{-1})\bmod4g$ computed separately. The first-hit tuples also agreed with direct modular inversion for every prime in the [11,250-input sample](Inverse.md). These finite runs supply no proof that every prime has a hit.

I refreshed the [standard batch inversion reference](https://github.com/cp-algorithms/cp-algorithms/blob/69d14319efb7c2fee2e0cdda0bd325edba39e613/src/algebra/module-inverse.md) and [Elsholtz–Tao](https://arxiv.org/abs/1107.1010) for context.
