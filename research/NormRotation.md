# Rotating a nonresidue into new divisor tests

[Lean supply](../ESC/NormRotation.lean) · [Two progressions](../ESC/TwoResidues.lean) · [First review](reviews/NormRotation.md) · [Second review](reviews/TwoResidues.md) · [Independent enumeration](../scripts/norm_rotation.py)

The [sign rigidity argument](SignStrategy.md) identifies the limit of expanding the positive part of the binary tensor test. Here the starting point is a source of actual prime factors before any search for a projective pair. It supplies candidate primes at every Mordell input. **The step from those primes to a divisor remains open.**

## A construction in all six classes

Write $\chi$ for the quadratic character modulo the prime $p$. Take any prime nonresidue $E<p$. Since $\chi(-5)=1$, choose $0<U<p$ with
$$U^2+5E^2=pn,\qquad \gcd(E,U)=1.$$
The two roots add to $p$, so at least one works. No assumption on Type II or on either form at five is required. [NormRotation.seed](../ESC/NormRotation.lean) checks this choice. The least nonresidue is one possible $E$.

More generally let $p\mid U^2+D E^2$, $\chi(E)=-1$, and $D<h^2<p-D$. Then
$$
V_h=(h^2-D)E+2hU,\qquad E V_h+U^2+D E^2=(hE+U)^2 .
$$
The right side cannot vanish modulo $p$, since this would imply $p\mid(h^2+D)E^2$. Thus $\chi(V_h)=-1$. This amounts to multiplying by a square in the quadratic ring and taking one coordinate. For primitive $(E,U)$ a prime of $V_h$ that avoids $2h$ cannot divide $E$. At $h<k$ a shared prime outside $E$ divides $(k-h)(hk+D)$ by eliminating $U$.

For $D=5$ take $h=3,5$. The three numbers
$$E,\quad 2E+3U,\quad 2E+U$$
each supply a prime of negative character. **No two choices can coincide.** The excluded primes divide 2, 3 or 5 and have positive character. The theorem **available** includes existence of the starting nonresidue. The [signed extension](reviews/NormRotation.md) gives seven distinct prime factors on paper, using both signs and one additional pair. Some factors can exceed $p/2$ and have no short rows.

## The exact check for a chosen prime

Use the [one-copy reflected test](ReflectMark.md). For $A=4q$, $p+s=AW$, $0<s<p$ we need $r\mid W^2$ with $s\mid Ar+1$. Let $0<k<A$ solve $pk+1=AC$. Then $s,k\equiv3\bmod4$. The Lean theorem **TwoResidues.row** gives an equivalence with finding a positive divisor $d\le W$ of $W^2$ in either of these progressions.
$$
d=(ks-1)/A+js \quad\text{or}\quad
d=s-(pW\bmod s)+js,\qquad 0\le j\le\lfloor W/s\rfloor .
$$
The first starting value is $kW-C$ and lies strictly between 0 and $s$. The Lean theorem uses an equivalent positive residue expression valid even without minimality of $k$. In the second case $d=W^2/r$. Multiplying $Ar+1$ by $d$ and using $AW=p+s$ gives the second class, with cancellation valid since $s$ is coprime to $W$. Either $r$ or $d$ is at most $W$. The first progression is empty when $(k-1)s>p+1$.

### Transpose a whole reciprocal offset on paper

For $t=k+Aj$, $j\ge0$, put $C_t=(pt+1)/A$. There is a short row with $st=Ar+1$ and $r\mid W^2$ **if and only if**
$$d\mid C_t^2,\qquad d\le C_t,\qquad t\mid d+C_t.$$
Indeed $tW=r+C_t$ and $(t,r)=1$, so $r\mid C_t^2$. Complementation preserves the residue since $(C_t,t)=1$. Take the smaller divisor. Conversely set $W=(d+C_t)/t$. Then $s=AW-p=(Ad+1)/t$ is a positive integer and $s\le p+2/t$. Since $t\ge3$, one has $s\le p$, and equality would imply $A\mid2$. Coprimality gives $d\mid W^2$. This statement allows both short-divisor progressions. The [first progression alone](reviews/TwoResidues.md) imposes the extra restriction $(t-1)d\le C_t$ on the original divisor. The distinction matters when using only $t=k$.

## What rotation changes

For the [two forms at five](GapStrategy.md), write $p=r^2+5s^2$ and $x^2+5y^2=A_0$ or $B_0$, with $A_0=(p+5)/6$, $B_0=(5p+1)/6$. Then
$$(E,U)=(|ry\pm sx|,|rx\mp5sy|)$$
has the required norm. Neither a negative sign nor coprimality is automatic for these particular coordinates. The [review](reviews/NormRotation.md) enumerates all representations at both examples. It checks a stronger failure than testing only prime coefficients. Even arbitrary products of the original coordinate primes miss the [norm test](NormDivisor.md) with $4du<p$. This is a finite computation, distinct from allowing a selected prime to divide a coefficient with unrestricted additional factors.

| $p$ | $(E,U)$ | New factor | $(W,s,r)$ in the one-copy test |
|---:|---:|---|---|
| 51769 | $(1818,20741)$ | $19\mid2E+U$ | $(682,63,232562)$ |
| 1194769 | $(264543,916322)$ | $23,37,107\mid2E+3U$ | $(12987,35,27)$, $(8073,35,13)$, $(2792,207,487204)$ |

Lean checks the selected norms, signs, divisibilities and solutions. At 1194769 even the one-copy tests at **all six** original negative primes fail. At 51769 one of the original primes, 131, already works in this more flexible test. Both examples have a Type II hit at index 5.

## Falsification tests using the least nonresidue

Run **python3 scripts/norm_rotation.py**. The script compares the two progressions against direct divisor enumeration and checks the least reciprocal offset by factoring $C_k$. Use both primitive roots below $p$. The positive list uses $E,2E+U,2E+3U$. The signed list adds $|2E-U|,|2E-3U|$. Include every prime factor of negative character, even when a factor occurs twice.

| $p$ | $E$ | Positive list hits | Signed list hits | Signed hits at $t=k$ |
|---:|---:|---|---|---|
| 120121 | 19 | 23, 37 | 23, 31, 37 | 23, 31, 37 |
| 3072001 | 29 | none | 109 | 109 |
| 21079081 | 31 | none | 73 | none |

**TwoResidues.replace120121** checks by kernel reduction that every short one-copy row at 19 fails, and verifies the two positive replacements. The original obstruction was known from [LeastSupplier](LeastSupplier.md). This input has a solution at offset 3. The other two separations are outside Lean.

* At 3072001 the positive list is $29,89,1069,1697,16519$. All miss. Taking $U=1436678$ supplies $109\mid U-2E$, with $(W,s,r)=(7084,16623,4232)$. This prime passes the first three offset exclusions but has a fixed Type II hit at $s=15$ with divisor 101.
* At 21079081 the nine signed candidates all miss $t=k$. The factor $73\mid 3\cdot9475737-62$ works with $W=72189$, $s=107$, $r=193009323$. The complementary divisor is just $27$, the first term of the second progression. The reciprocal offset is $526717031=131+292\cdot1803825$. This input already has an offset-3 solution.

These controls retire the respective unconditional shortcuts. They do not test the premise of full QuickII failure.

## What would actually force the missing divisor

For a primitive seed with $pn=U^2+5E^2$, an odd negative prime $q\nmid E$ can divide some $V_h$ with unrestricted $h$ exactly when $q\mid n$ or $(n/q)=-1$. Indeed $(hE+U)^2\equiv pn\bmod q$ is necessary and sufficient, and $(p/q)=-1$ by reciprocity. One can lift $h$ to be positive, large and zero modulo $p$ to preserve nonvanishing in the square identity. Such a lift has no size guarantee. Thus simply allowing arbitrary rotations can replace the search by another character test.

A more restrictive test retains the specific signed form. If $q\mid aE+bU$ with $q\nmid b$, then $b^2np\equiv(a^2+5b^2)E^2\bmod q$. On a reciprocal row $pt+1\equiv0\bmod q$ this forces
$$
(a^2+5b^2)E^2t+b^2 n\equiv0\bmod q.
$$
For the two pairs of slopes $(2,\pm1),(2,\pm3)$ the coefficients are 9 and 49. The relation is automatic once the row and factor are chosen. The missing construction is to use this arithmetic to supply a divisor in one of the two progressions. For the complementary case, try to force a small $v$ first and use $s\mid p^2+4qv$, $4q\mid s+p$ and $v\mid((s+p)/(4q))^2$. A proof must create the factor or a different solution under full Type II exclusion. Increasing the number of labels alone gives no such implication.
