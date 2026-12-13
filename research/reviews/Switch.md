# Independent review of the two-row obstruction

I checked [Switch.md](../Switch.md), SHA-256 prefix `71b29510a7fe`, and [the script](../../scripts/switch_rows.py), `cfe4fc1394dd`. I found no gap in the stated conditional result. The argument below strengthens the quantifiers using two smaller counting exponents. All analytic and arithmetic arguments here are on paper.

## Checks on the original construction

The valuations of both affine rows away from $q$ are those of $h$ at all specified small primes. At 2, the loss of two powers from the division by four is covered by the chosen modulus. At $L$ the two numerators are $t-1$ and $1-t$ modulo $L$, both units. At primes outside the modulus fewer than $2B$ classes are ruled out. Admissibility needs no pairwise distinctness of the roots modulo each such prime. Their distinctness over the rationals suffices for the affine forms. The original witness $uv,up,pv$ had numerator $p+v+u$ over $puv$. This was corrected during review to $uv,up,puv$, giving $p+v+1=4uv$ since $4u=L+1$ and $Lv=p+1$.

For the local exclusion with $q\nmid t$, if $e>0$ then $q\nmid h$. For $a\mid h$, $t\equiv-1\pmod{4a}$ makes $(a/t)=1$ by reciprocity and the supplement at 2, even for composite $t$. An even exponent would give opposite signs in the Jacobi equation. Cancellation of the common gcd of two divisors is legitimate since $h$ is a unit. In the other case, $q\mid t$, powers of $p$ have exponents at most two, and a congruence of degree one or two in the unit $c$ has at most two roots modulo the odd prime power, including when that modulus is not squarefree.

## Strengthening the first counting bound

In the notation of [Switch](../Switch.md) count **tuples** of positive integers with
$$4nabm=Ra+b+n,\qquad d=4nbm-R=(n+b)/a.$$
There are at most $R^{2/5+o(1)}$ such tuples. Interchange $n,b$ if needed so $b\ge n$, and use $nbm\le R/2$ as in the note.

* If $d\le R^{2/5}$, then $4nbm=R+d$. Enumerate $d$ and the ordered factorizations of the product. The variable $a$ is determined.
* If $b\ge R^{3/5}$, then $nm\le R^{2/5}$. For each such pair $d\mid R+4n^2m$ by the displayed equations. Thus $d,b,a$ have $R^{o(1)}$ possible choices per pair.
* Otherwise $a\le 2b/R^{2/5}$ and $\min(n,m)\le\sqrt{R/b}$. Thus $a\min(n,m)\le2R^{2/5}$. For given $a,n$, $b$ divides $Ra+n$ and $m$ is determined. For given $a,m$, use
  $$(4amb-1)(4amn-1)=4Ra^2m+1.$$
  Factorization determines $b,n$.

The number of ordered pairs with product at most $T$ is $O(T\log(2T))$ by summing $T/j$. All counted factorizations have arguments polynomially bounded in $R$, so the $o(1)$ can depend only on $R$.

## Strengthening the second counting bound

Write $Q=q^j$, take $a\ge b$ and let $nt=Q(a+b)$ with $t=4abm-1$. We have $nbm\le 2Q/3$ and
$$D=4nmb-Q=(Qb+n)/a>0.$$
The two smallest of $n,m,b$ have product at most $Q^{2/3}$. For each possible pair enumerate $D$ by divisibility.

| Known pair | Multiple of $D$ |
|---|---|
| $n,b$ | $Qb+n$ |
| $n,m$ | $Q^2+4n^2m$ |
| $m,b$ | $Q(4mb^2+1)$ |

The second and third entries follow by multiplying the first multiple by $4nm$ or $4mb$ and reducing modulo $D$. This recovers the missing variable and $a$. The number of tuples, including the possible divisor pairs, is $Q^{2/3+o(1)}$.

## One fixed prime for every finite range

**For every sufficiently large prime $q$, there is a single $q$-adic unit $c$ of nonsquare reduction which excludes all the local block successes, however large the finite cutoff is taken.** This does not assert any one ordinary prime works for infinitely many offsets.

Use normalized Haar measure among units of nonsquare reduction. Each class modulo $q^j$ has measure at most $3q^{-j}$. For the first case of the local construction, discard $c\equiv-t,-t^{-1}\pmod{q^e}$ for each offset counted with $R=q^r$, $1\le r\le2e-1$ odd. By the first strengthened bound, with exponent weakened to $17/40$ for large $q$, the total measure removed is
$$\ll\sum_{e\ge1} e\,q^{-3e/20}=o(1).$$
In the second case discard the roots of $ac^i+b=0\pmod{q^j}$ for the counted tuples, allowing both orientations and $i=1,2$. By the second bound, with exponent weakened to $3/4$, the total is
$$\ll\sum_{j\ge1}q^{-j/4}=o(1).$$
Remove the countably many exact zeros of $c+t$ or $ct+1$ in the $q$-adics. There is still positive measure left.

Fix any surviving $c$. For any finite prefix $B\ge q$, prescribe $p$ in a sufficiently deep residue of $c$ to fix the valuations of both forms at $q$ for that prefix and the residues at all $q$-parts of the offsets. Prescribe the remaining prime powers and $L$ as in the original construction. All local exclusions then apply. **Under Dickson**, this gives infinitely many solvable prime inputs for every such prefix at the same fixed $q$, missing both rows at every offset in the prefix. In particular no finite cutoff depending only on that least nonresidue suffices for these two searches under that hypothesis. The unconditional statement concerns the cofactors treated as indivisible blocks. Unlike [the fixed-length sieve](../FreshBarrier.md), this argument needs simultaneous primality to justify treating every cofactor that way.

## Finite controls

The published script returned 578 checks. Independently I reconstructed the residue at each $t$ by lifting the exceptional class to the least $q$-power greater than $4q^2$, taking the other part to be 1, and directly enumerating divisors of the small factor. This reproduced the $q=17,c=5$ check and passed for $(19,2),(23,5),(29,2),(31,3)$. As a negative control $q=11,c=2$ passes all 22 offsets marked by 11 through $4q^2$ but fails on the fixed row at $t=143$. There $h=36$, $p\equiv79\pmod{143}$ and the residues 4 and 139 occur and are opposite. These are finite checks of the residue model only.
