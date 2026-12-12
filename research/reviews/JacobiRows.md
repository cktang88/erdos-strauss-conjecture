# Review of moving the inverse modulus

**December 12, 2026 UTC.** I checked [JacobiRows.md](../JacobiRows.md), SHA-256 prefix `26740b2981c3`, against [the inverse test](../../ESC/Inverse.lean) and [the sign lemma](../../ESC/Remaining.lean). I found no gap. My independent check below also rules out lifts after removing the bound $11a\le g'$. This review concerns a mathematical argument on paper.

I searched OpenAlex and GitHub for Jacobi obstructions and reciprocity in Erdős–Straus. [Kastoris](https://doi.org/10.5281/zenodo.24695011) studies the sign of common divisors of solutions. [Dahan's composite witness analysis](https://arxiv.org/abs/2611.08717) and [Pasky's inverse notes](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md#L94-L105) offer comparisons for the sign argument. Here the sign at $g$ is tested on an arbitrary row, including ones that provide no solution.

## Checking the movement

Since $r,t\equiv3\pmod4$, they are at least 3 and $N=(rt-1)/4>0$. From $4gc\equiv-1\pmod r$ both $g$ and $c$ are units modulo $r$, with product of symbols $-1$. The sign flip lemma applies at every positive divisor of $X=(p+r)/4$ because $4X=p+r$. It does not require $r$ to be prime.

There is a small bound issue when enlarging the modulus. If $X/g=1$, the starting modulus is already maximal. Otherwise $p=4gu-r>4g>r$ and $G\le X<p/2$. Either way $G=\gcd(X,N)$ is eligible. Any modulus $h$ with the same ordered pair satisfies $h\mid G$. A direct hit there gives $N\mid h^2$, hence $N\mid G^2$. Conversely $N\mid X^2$ implies $N\mid G^2$ by taking each prime valuation, since $2\min(v_q(N),v_q(X))\ge v_q(N)$. This is precisely the condition $H(N)\mid X$. Without the starting row, taking $g=H(N)$ still constructs a solution from the congruence for positive $r,t\equiv3\pmod4$. No claim about least residues at that $g$ is needed.

At $p=12721$ I obtained $X=3276$, $N=45864$, $H(N)=1092$. At $g=126$ the quotient $364$ exceeds $g$, excluding every lift. The direct hits with this pair are exactly $1092$ and $3276$.

## A stronger exclusion for the progression

The class $7561\bmod600600$ is reduced. I checked $239$ and $359$ are prime, $N=21450$, and $\gcd(143,13+1001k)=13$ since $1001=7\cdot11\cdot13$. Thus $G=1950$ for the whole progression. Reducing at the initial prime $7561$ gives the signs $+1,-1,+1$ at $150,13,11$, respectively. Their periods $600,52,44$ all divide $600600$. Transferring the factor 13 gives a negative symbol at $G$, while $11\nmid G$.

For any modulus $h$ preserving the pair write $j=1950/h$. Its quotient is $11j$. A direct hit is impossible as $11\nmid1950$. Consider a positive lift $a=11j+k b$ with $k\ge1$ and $b\in\{239,359\}$, requiring just $a\mid h$. Then $m=1950/a$ divides $1950$, $j\mid m$, and $m\le8$ because $a>239$. All possibilities for $kb=1950/m-11j$ are as follows.

| $m$ | Possible differences |
|---:|---|
| 1 | 1939 |
| 2 | 964, 953 |
| 3 | 639, 617 |
| 5 | 379, 335 |
| 6 | 314, 303, 292, 259 |

None is a multiple of either $239$ or $359$. Increasing both factors by positive multiples of $4h$ would add at least $4h$ to the quotient, exceeding $h$. Hence **all lifts in this ordered pair fail even without the small-quotient and lift-size restrictions**. This leaves other ordered pairs available. The progression lies in a Mordell class and is not asserted to survive the four offsets or fail Type II throughout.
