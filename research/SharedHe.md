# When a divisor of the norm also witnesses the two affine tests

[HeAlmostAll.lean](https://github.com/Adeel-19U/erdos-straus-lean/blob/fa8114f306dd0d07557a528289101219b32b21dc/optimality/Optimality/HeAlmostAll.lean) uses odd divisors $q$ with $e\mid q+1$ at offsets $e\equiv3\bmod4$. This note tests a pointwise use for the [branch at 11](../ESC/ElevenBranch.lean). The following calculation is on paper with a small exhaustive check.

Suppose $q$ is **also** a divisor of $p^2+44$. Allow $q$ composite. For $q\mid p+e$ or $q\mid ep+1$, the table lists all possibilities with positive $e$ and odd $q$. The residue in the last column is sufficient for the corresponding arithmetic congruences. Additional restrictions on $p$ may exclude it.

| Row | $e$ | $q$ | $p\bmod q$ |
|---|---:|---:|---:|
| Fixed | 3 | 53 | 50 |
| Fixed | 15 | 269 | 254 |
| Fixed | 47 | 751 | 704 |
| Fixed | 59 | 235 | 176 |

**No reciprocal row occurs.** At a Mordell prime $p=4M+1$, the fixed row has $x=(p+e)/4=M+(e+1)/4$. Then $q\mid x$ by oddness. Taking $r=x/q$ gives $r\mid x^2$ and $e\mid x+r$ since $e\mid q+1$. This is exactly [Transfer.FixedAt](../ESC/Transfer.lean). The last two rows supply exclusions beyond offsets 3 through 15, including one from a composite divisor.

## Reduction to a finite check

Write $q=ke-1$ with $k$ even and positive. In the fixed row $q\mid e^2+44$, so $L=(e^2+44)/q$ satisfies $L\equiv-44\bmod e$. Hence $L\ge e-44$. If $e>44$ then
$$
e^2+44\ge(2e-1)(e-44),
$$
which gives $e\le89$.

In the reciprocal row multiplying the norm by $e^2$ gives $q\mid 44e^2+1$. Thus $(44e^2+1)/q=be-1$ with $b$ positive and even. On expanding,
$$
(kb-44)e=k+b.
$$
Since $k,b\ge2$, $k+b\le kb$. Then $e\ge3$ gives $kb\le66$. Since $kb-44$ is positive and divisible by 4, $e\le16$. The following Python loop checks both rows with the larger bound.

~~~python
from sympy import divisors
for e in range(3,90,4):
    for side, n in [('fixed',e*e+44),('reciprocal',44*e*e+1)]:
        for q in divisors(n):
            if q%2 and (q+1)%e==0:
                print(side,e,q,(-e if side=='fixed' else -pow(e,-1,q))%q)
~~~

This argument needs the **whole** $q$ to divide the norm. It leaves open the case of $q$ with only one shared factor. A plausible next experiment puts $q=\ell z$, requiring $\ell\mid p^2+44$ and $z$ coprime to the norm. Track both divisibilities at the same offset. Simply increasing the range of $e$ while keeping $q\mid p^2+44$ cannot yield more rows.

## Follow-up with just one shared prime

The [independent check](reviews/SharedHe.md) found hits at 49 of the 68 early-filter norm misses below $10^7$ when only one prime of $q$ is shared. I reran the test grouping by the common prime. All 49 already have a hit with 3 or 5. Across all accepted triples of input, offset and divisor, counting the two rows separately, 60 share 3 and 50 share 5. The only other occurrence is $p=3359281$, $e=11$, $q=5609=71\cdot79$ in the reciprocal row. It already has a hit sharing 5. Moreover $79\equiv2\bmod11$ and $3\cdot71\equiv4\bmod11$ are factors of $(11p+1)/4$, so the [small-root pattern](SmallRoot.md) already applies.

To reproduce, use [candidates and miss](../scripts/eleven_rescue.py) as in the review, enumerating both $F=p+e,ep+1$ through offset 99. For each odd $q\mid F/4$ with $e\mid q+1$, count $\ell=\gcd(q,p^2+44)$ when it is prime, $q>\ell$ and $\gcd(q/\ell,p^2+44)=1$. This small survey does not establish a general bound for partial sharing.
