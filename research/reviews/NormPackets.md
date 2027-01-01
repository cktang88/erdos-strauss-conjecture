# Review of the single-target odd packet

**Verdict.** The [packet test and its separation theorem](../../programs/C.md#january-1-2027-utc--c3-positivity-of-an-odd-packet) pass paper review. The sign bound concerns a specified use of aggregate magnitudes. Exact magnitudes carry additional information, as explained below. There is no general claim about running time or an arbitrary prime.

## Positivity and propagation

For a complete list of blocks the complement involution sends $b+j$ to $b-j$. Hence all the centered coefficients $D_h$ are real. The two character sums over all frequencies and over even frequencies pick out $nC_0/M$ and $n(C_0+C_{n/2})/(2M)$ respectively. Subtraction proves the odd-packet identity, including the factor of two. A strict positive lower bound gives $C_0>0$. With a corresponding block divisor $s$, write $a=(p+s)/(4q)$ and $v=(p+N/s)/(4q)$. Both are integral since $s\equiv-p$ is a unit and $N\equiv p^2$ modulo $4q$. The identity $4qav=p(a+v)+1$ proves both the equation for the decoded triple and $\gcd(a,v)=1$.

For (P) one can also center the two random characters with indices $i,-j$ under the subset probability measure. Cauchy–Schwarz gives
$$
 (D_{i+j}-D_iD_j)^2\le(1-D_i^2)(1-D_j^2).
$$
If a sign were missing because of a zero coefficient or the product were negative, (P) would contradict this inequality. Thus every propagated sign is forced. If $C_0>C_{n/2}$, the true odd sum is at least $n/(2M)$. Replacing all signs below $\eta=1/(4M)$ by negative ones costs at most twice $n\eta/2$, leaving a strictly positive margin.

The lattice induction works even with tied minimal norms. The two half-vectors are in the box by convexity and symmetry. Their squared norms sum to $(\|u\|^2+\|v\|^2)/2\le\|u\|^2$, and neither is zero unless $u=\pm v$. There are at most $2^{k+1}$ represented classes modulo twice the lattice. In each small cell, a difference frequency has squared magnitude above $1-\eta^2$, so one other coefficient of magnitude at least $\eta$ suffices to force the third sign. Finally, the dimension argument uses the projection of the solution space of the available sign equations. It needs no access to the labels to choose a basis. This general bound can require high precision as $k$ grows.

## The fixed-precision family

* The selected labels sum to 45. The final label 1 makes the total exactly $2b=46$, so there is no additional sign in the cosine product. The estimates $(3/4)^8 2^{-15}>10^{-6}$ and $0.98^{31}>1/2$ leave strict slack. On the tail the factors respectively give $2^{-15}$ or $2^{-8}$. The first coefficient with squared magnitude above $1-10^{-13}$ suffices for each propagation step through $n/6$. The certified positive mass is at least $n/80-O(1)$, larger than $n/200$. The determinant proof can therefore use fixed precision throughout this family.
* Reduction of generators modulo $q$ covers all generators of the subgroup of squares, since $(q-1)/2$ is odd. Each forbidden value of $p$ excludes at most 23 choices. The earlier constant-exponent exclusions also apply here since $x\equiv p/4$. Distinct auxiliary residues above $q^3$ give distinct prescribed primes using Linnik. Reciprocity gives two simple roots at each one, neither zero nor $-q$. Since $p\equiv1\pmod{4200}$, $q\equiv3\pmod8$ and $q\equiv1\pmod{525}$, the integer $x$ is odd and a unit at $3,5,7$. Also $N\equiv5\pmod{25}$ and $2,3,7,q$ do not divide $N$.
* The level $X^{1/3}$ fits below the Bombieri–Vinogradov range after multiplication by $F=L^{O_\theta(1)}$. For $z=X^{1/20}$ the lower linear sieve parameter is $20/3>2$. At rough $x$, occurrence counts are bounded. Eliminating one prime in a mixed pair leaves a nonzero exponent of absolute value at most two on the other. A progression for the remaining prime has length parameter $\gg z/F$ in viable cases. The sieve on the two linear forms to $X^{1/1000}$ is within this range. The reciprocal sum over the restricted prime classes is $O(1/q)$ and that over the rough cofactors is bounded. This preserves the lower-bound scale $B$.
* For unused factors, extra powers contribute $O(B)$ in total multiplicity through $V$ and the first powers beyond $V$ at primes below $V$ cost $o(B)$ in count. For the factorial moment the selected product of $j$ primes is at most $X^{\xi/80}$, and their total reciprocal mass is $O(j/H^2)=o(1)$. Thus omitting their local factors from the upper sieve costs a bounded multiplier. The mean bound $(1+\alpha)H+O(1)$ uses $2/r$ below the cutoff and average root count one above it. The ratio $\lambda/(t-j)$ is bounded strictly below one at fixed $\xi$, so the factorial-moment deletion is $o(B)$.
* For any disjoint grouping, Parseval gives $\sum_h w_h\ge n/2^{k'}$. The old rule can gain at most two per retained term against the absolute tail. Even an optimum choice therefore needs more than $n/2^{\Omega(N)+1}-1$ terms. The density-zero assertion concerns the constructed set including its congruence and roughness restrictions.

## Exact magnitudes

The [rigidity proof](../../programs/C.md#what-exact-aggregate-magnitudes-already-determine) also passes. Reality and rational coefficients force a common ratio $\pm1$ over primitive roots at each nonzero order. For an odd prime step $t\ell^e\to t\ell^{e+1}$, use the same prime-to-$\ell$ root $\xi$ at both levels. If $e=0$ all factors are units, since a factor with $\xi^{a_i}=-1$ would already vanish. Otherwise every exceptional factor has $v_i<e$. For $s=e,e+1$ we have $\varphi(\ell^s)>\ell^{v_i}$, so intermediate terms in the binomial expansion vanish after normalization and reduction. The highest term has coefficient one because the exponent $\ell^{v_i}$ is odd. The leading unit of the factor is consequently $a_i/\ell^{v_i}$ at both levels.

The valuation sums agree between the two polynomials at each level by equality up to sign. Thus the **ratio** of normalized units has the same residue at the two levels, even when each original polynomial reduces to zero. The residue distinguishes the signs. All odd orders connect to order one. All nonzero even orders connect upwards to $n$ since $n/2$ is odd and nonvanishing propagates upwards through odd steps. This leaves only a common odd-frequency sign choice, equivalent to translation by $n/2$. The formal examples at $n=6$ give center counts 2 and 0, so the ambiguity can change positivity.

## Finite controls

I ran the [exact replay](../../scripts/norm_packets.py) and checked the rational enclosures, the treatment of a self-conjugate frequency and the strict test for the old lower bound. In that bound the lower total is decreased by twice the largest remaining upper weight, granting the most favorable sign to each retained pair. For a separate numerical check I built the centered count array by integer circular shifts, transformed it by FFT and recomputed the closure on all signed residues. This gave the following sample counts. The rational replay supplies the rigorous inequalities.

| $q$ | $(C_0,C_{n/2})$ | Packet samples | Old lower bound |
|---:|---:|---:|---:|
| 311 | $(2,0)$ | 10 | 14 |
| 67 | $(2,0)$ | 2 | 9 |
| 3191 | $(2,0)$ | 13 | 136 |
| 6271 | $(2,0)$ | 4 | 368 |

The scan limit and the 16-sample cap matter. A failed scan does not exclude a divisor at the target.

## Ordered prefixes and Lean checks

I ran the [ordered replay](../../scripts/norm_ordered.py). An independent FFT of the exact centered subproduct counts reproduced the per-row pass counts across 120 eligible rows and 369 prefixes. Of these prefixes, 23 met the signed head threshold and 18 passed the packet test. Taking the real part of the normalized prefix transform gives the normalized complete transform because the remaining block adds reflected counts by complementation. The rational replay retains uncertain cutoff terms and uses outward bounds of the correct sign. It tests the head threshold alone, without the cardinality test in (A), and uses all distinct norm primes as a finite surrogate for the medium interval.

The autocorrelation check compares primitive integer vectors. This is valid because the sum of the autocorrelation entries equals the square of the total count, so proportional vectors give identical normalized squared magnitudes. The two possible centers differ by the tested half-turn. The four orders gave 17, 48, 290 and 380 distinct normalized autocorrelations, respectively, each with one count vector up to that symmetry and scaling.

I rechecked all eight [Lean lemmas](../../ESC/NormSigns.lean) with Lean 4.36.0. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The determinant proof covers the singular case. The mass and packet conclusions assume the appropriate inversion identities and error or sign bounds. The proofs of these inputs and of asymptotic supply remain on paper.
