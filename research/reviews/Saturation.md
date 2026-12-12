# Independent review of divisor-residue growth

**December 12, 2026 UTC.** I found no mathematical gap in [Saturation.lean](../../ESC/Saturation.lean) or the [density examples](../Saturation.md). I recompiled the module at SHA-256 prefix `725dd8ae67b2` against the local dependencies with Lean 4.36.0. All four public theorems reported only `propext`, `Classical.choice` and `Quot.sound`. The finite searches remain separate computational checks.

## Source comparison and proof

I checked [Liu's latest record](https://zenodo.org/api/records/24885066/versions/latest) and the [December 6 paper, p. 6, §§4.3–4.4](https://doi.org/10.5281/zenodo.24885066). Binary growth and the joint encoding using the divisors of $px$ are already in that source. [Di Vito's reduced-fraction necessity proof](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/89321c2fdb7366d00aedf859f7a10a04ab2b51c4/egyptlean/Egyptlean/Basic.lean#L173) uses the same coprimality assumption. [Hughes's half-system statements](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/Challenge.lean#L297) concern the Type II branch. The local proof includes both branches by using the full denominator $b=nx$ of the residual fraction.

The cancellation in the forward implication requires $\gcd(t,b)=1$. Writing $d=uv\mid b^2$ with $u,v\mid b$ gives $d+b=v(u+b/v)$. Hence a successful factor pair provides opposite residues of divisors of $b$. The converse uses the two divisors directly. In a stress test of every reduced case with $1\le n\le150$ and $n/4<x\le n$, I independently enumerated both divisibility conditions for factor pairs of $b^2$. All 3,415 cases agreed with the opposite-residue predicate. There were 2,626 failures.

The growth proof keeps the **final** stabilizer $K$ fixed throughout. Each partial product $m$ has $K S_m\subseteq S_b$. If $q$ is outside $K$ and $qm\mid b$, choose $d\mid b$ with $qd\bmod t$ outside $S_b$. The split $d=uv$, $u\mid m$, $v\mid b/m$ remains valid with repeated factors. An intersection $kqu=ji$ modulo $t$ with $i\mid m$ and $k,j\in K$ would give $kqd=jiv\in S_b$. Multiplication by $k$ permutes $S_b$, so cancellation contradicts the choice of $d$. The new orbit has size $|K|$ since $qu$ is a unit. This establishes growth even for a list of composite factors whose product divides $b$.

As a sharp case with repeated exceptions, take $n=1089$, $x=277$, $t=19$. Then $b=3^2\cdot11^2\cdot277$ and

$$S_b=\{1,2,3,4,6,7,9,11,14\},\qquad K=\{1,7,11\}.$$

Only the two occurrences of 3 lie outside $K$. There is no opposite pair and $(2+1)|K|=|S_b|=\varphi(19)/2$. In the smaller example at $n=1201$, the two equalities with an empty list hold at $x=304$. At $x=303$ only the upper bound is tight for that list.

## Independent full scans

I trial-checked primality, then sieved totients and prime factors. For each $p/4<x<p/2$, I formed $S$ from the divisors of $x$ and their multiples by $p$. Separately I doubled the prime exponents of $x$ and tested every $c\mid x^2$ until $t\mid c+x$ or $t\mid4c+1$. The result always agreed with $S\cap(-S)\ne\varnothing$. At successful offsets I generated the subgroup $J$ from 1 by multiplying by prime factors of $px$ until closure or size at least $2|S|$. At failures the strict subgroup test is impossible by sufficiency.

| $p$ | Offsets | Hits | First $t$ | $2\lvert S\rvert=\varphi(t)$ | $2\lvert S\rvert>\varphi(t)$ | $-1\in J$, $2\lvert S\rvert>\lvert J\rvert$ |
|---:|---:|---:|---:|---:|---:|---:|
| 87481 | 21870 | 34 | 31 | 7 | 0 | 1 |
| 944329 | 236082 | 64 | 47 | 7 | 0 | 0 |

At $87481$, $t=31$ gives $p\equiv-1$, $|S|=8$ and $J=\{\pm1,\pm2,\pm4,\pm8,\pm16\}$ of order 10. The subgroup test succeeds here. At $944329$ I also checked $2|S|\le|SS|$ at every successful offset. The first has $|S|=22$ and $|SS|=46$. This second example is needed to exclude strict density even within the generated subgroup. Neither case establishes complete Type II failure or addresses every residual prime.
