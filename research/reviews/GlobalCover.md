# Independent review of primitive slope windows

**Pass.** I replayed [GlobalCover.lean](../../ESC/GlobalCover.lean) at SHA-256 prefix `5d5c50503cd5` and checked the statements of all five public results. The axiom lists for `gap`, `same_bin`, `count`, `obstruction` and `available_of_rows` contain only `propext`, `Classical.choice` and `Quot.sound`. I checked [the note](../GlobalCover.md) and [the script](../../scripts/global_cover.py) at prefixes `44648ca624c1` and `c3398198d457`.

The level uses integer division. A true slope difference at least $q/A^2$ gives a floored level difference at least the integer $q$, enough for injectivity within each bin. Reducedness excludes repeated slopes. Under total Type II failure every prime is available by the linear implication, so the obstacle is to bound the covering primes independently. The refined lcm bound is valid because primitivity excludes a common covering prime from both denominators. The finite certificate keeps the full $h$ transferred from the original forbidden divisor. The short index bound need not hold for this particular $h$.

I reran the script and independently generated every $r\mid x^2$ at $x=M+j$ by writing $r/x=b/c$ in lowest terms with $bc\mid x$. This gives 38 fixed certificates with maximum $(4h-1,j,r)=(34802799,10,339301250)$ and no label divisible by 19. At offsets $3,7,11,15$ I also tested directly that the divisor classes of $p(p+t)/4$ avoid their own negatives modulo $t$. Both windows have the stated levels, signs, local misses and capacities. The examples do not satisfy complete Type II failure.

## A sharp refinement on paper

Suppose $r+1$ distinct primitive directions share $q$, where $r\ge2$ and $A\ge r^2$. Their integer level span satisfies
$$
W\ \ge\ \left\lfloor\frac{rAq}{A-r}\right\rfloor .
$$
Indeed the fractions $b/a$ with $b=(ap+u)/q$ are reduced and $u/a=q b/a-p$. In ascending order write them $b_i/a_i$. I claim their real span is at least $r/(A(A-r))$.

If a denominator repeats, the span is at least $1/A$, sufficient as $A\ge2r$. Otherwise each adjacent gap is at least $1/(A(A-1))$. If any adjacent determinant exceeds one, the total span is at least $(r+1)/(A(A-1))$, sufficient since $A\ge r^2$. Assume all adjacent determinants equal one. Any triple with outer determinant at least three contributes at least $3/(A(A-1))$ to the span, again sufficient after summing the remaining gaps. If the outer determinant equals one then the middle denominator is the sum of the outer two, by the determinant identity. Thus the triple spans at least $4/A^2\ge3/(A(A-1))$.

In the remaining case each outer determinant is two. The same identity gives $a_{i-1}+a_{i+1}=2a_i$. The denominators form a strictly monotone integer arithmetic progression. After reversal if needed, $a_i\le A-i$ for $0\le i\le r$. The sum of the gaps is therefore at least
$$
\sum_{i=0}^{r-1}\frac1{(A-i)(A-i-1)}=\frac{r}{A(A-r)}.
$$
Multiplying by $qA^2$ and flooring gives the claim. At $A=7,r=2,q=19$ this forces $W\ge53$, reached exactly in the note. Those three directions satisfy $u=35a+19$ with $a=7,6,5$. This strengthens the one-prime separation bound without supplying a global contradiction.
