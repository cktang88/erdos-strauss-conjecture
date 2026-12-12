# Independent review of the reciprocal progression

December 12, 2026 UTC. The [Lean module](../../ESC/SecondPrime.lean) at SHA-256 prefix `f4819e37ae6e` and the [note](../SecondPrime.md) at `594c175cf1d6` agree. I rebuilt the module and checked the eight public theorems with `#print axioms`. All used only `propext`, `Classical.choice` and `Quot.sound`. Both the distinct-factor assertion and the 19-offset obstruction hold in their stated scope. A strictly decreasing **switch to the other row** succeeds on the same input.

## Distinct factors and descent

With $pt_0+1=4qm_0$ and $t_j=t_0+4qj$, the quotient $m_j=m_0+pj$ satisfies $4qm_j\equiv1\pmod p$. For odd $p$ and $J(q,p)=-1$ this forces $J(m_j,p)=-1$, including the case $q\mid m_j$. The prime-factor extraction thus never requires an assumption that the first copy of $q$ is the only one. For $i<j$, the same prime $r$ at both positions would divide $p(j-i)$ and could not divide $p$. Consequently $r\mid j-i$. The natural subtraction in `period` is used with the larger index first in the difference. The arbitrary-interval assertion follows from `separated`, while `injective` explicitly uses the initial interval indexed by `Fin L`.

In the least-residue setup $0<t_0<4q$, we have $m_0<p$ for $p>1$. Therefore $j<r$ implies $m_j<p(j+1)\le pr$. For $m_j=rh$, the asserted inequalities and positive character of $h$ follow. The row identity gives
$$
\frac{qh}{p}=\frac{t_j}{4r}+\frac{1}{4rp}.
$$
Since $4r\nmid t_j$, the fractional increment cannot cross an integer. Hence the floor on either side before the increment is the same. This proves the index formula and recovers the exact `same_row` threshold. When $q=\ell$ the new index is at most $j$ since $t_j<4q(j+1)\le4r(j+1)$. The least row for $r$ can equal the current offset, so the bound does not guarantee strict descent.

## Independent finite check

I ran the supplied SymPy code and also used trial division, binary Jacobi evaluation and a different search for decreasing moves. I confirmed primality of $1998049$, residue 529 modulo 840, $\ell=17$, the four initial exclusions and $t_0=27,m_0=793343$. Each of the first 17 cofactors has just one distinct negative prime factor, in order
$$
793343,29077,181,678749,3769,109,17,53,258119,
2346973,521,2819,67493,148711,296557,809581,409.
$$
In particular $q$ recurs as the selected cofactor prime at $t=435$.

For each reached $t$ I checked every smaller $s\equiv3\pmod4$ by factoring $\gcd(K_t,K_s)$. A move exists exactly when this gcd has a negative prime divisor. A negative composite divisor has a negative prime divisor, and any shared negative prime $r$ forces $4r\mid t-s$ since $p$ is a unit modulo $4r$. This method found precisely the additional offsets 79 and 291.

For the no-pair tests I generated the residue sets of divisors of $N^2$ for $N=K_t$ and $N=p(p+t)/4$, checking that $-N$ was absent for all 19 offsets. All these $N$ are coprime to $t$. Indeed a pair $a,b\mid N$ with $t\mid a+b$ would give $a(N/b)\equiv-N\pmod t$. Conversely split a divisor of $N^2$ as $ac$ with $a,c\mid N$, and cancel $c$ modulo $t$ to recover the opposite pair $a,N/c$.

The move $503\to715\to131$ uses negative primes 53 and 73. At the destination $K_{131}=73\cdot21\cdot42685$, and $21+42685=326\cdot131$. The successful pair uses $42685=5\cdot8537$, leaving 73 in the cofactor. A temporary Lean check verified [Negative.Reciprocal](../../ESC/Negative.lean) with $(t,q,u,v,d)=(131,8537,21,5,73)$.

## A decreasing escape by switching row type

Write $X_t=(p+t)/4$. From the **same** starting offset 503, retain the second negative prime 53 and switch to $X_{51}$. Here
$$
K_{503}=17\cdot53\cdot278862,\qquad
X_{51}=53\cdot25\cdot377,\qquad 1+53\cdot25=26\cdot51.
$$
This is a strict decrease. The offsets obey $503\cdot51\equiv1\pmod{4\cdot53}$ as in [DistinctRows](../DistinctRows.md). They are not congruent to one another modulo $4\cdot53$, which is why the reciprocal-only search cannot make this move.

Even the original negative prime works after a switch. From $K_{367}$ retain 17 at $X_{335}=237\cdot2108$, where $2108=17\cdot124$ and $237+2108=7\cdot335$. I independently checked both [Negative.Fixed](../../ESC/Negative.lean) witnesses in Lean, with $(t,q,u,v,d)=(51,53,1,25,377)$ and $(335,17,237,124,1)$. Thus the example excludes a decreasing strategy confined to shared factors of $K$. It leaves a strategy alternating $K$ and $X$ open.

I refreshed the [Kastoris](https://doi.org/10.5281/zenodo.24695011), [Newton](https://doi.org/10.5281/zenodo.23760689) and [Liu](https://doi.org/10.5281/zenodo.24885114) records and the GitHub revisions of [Murakami](https://github.com/planicrand/erdos-straus-depth-lean/tree/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c) and [Hughes](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984). The local progression proof uses elementary multiplicativity and divisibility, with no analytic distribution hypothesis.
