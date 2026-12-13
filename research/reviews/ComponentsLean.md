# Independent review of the three divisor bridges

**Pass by source inspection and separate arithmetic checks.** The SHA-256 prefixes below identify the files reviewed. Build and axiom checks are separate. None of the arguments uses an external preprint as an axiom.

## [PlacePacking](../../ESC/PlacePacking.lean) · `f168f998ab7b`

The specialization of [the minor argument](../ComponentsTensor.md) is exact. For positive $m,W_i$, failure at $i$ gives some prime $a$ with $2\nu_a(W_i)<\nu_a(m)$. Two failures assigned to that prime would contradict $m\mid W_i W_j$. Thus `count` bounds failures by $\omega(m)$, including $m=1$. Indices need not label distinct rows. Repeating a failed row would violate the cross condition.

In `force`, the norm uses $v$ while the cross condition uses $m$. The implication $m\mid x^2\Rightarrow v\mid x^2$ is an explicit input. The lemma `square` supplies it for squarefree $m$ and $v=m^2$. General prime-power reduction and sparse graphs remain on paper. The [numerator criterion](../../ESC/Numerator.lean) and scaling only need prime $p$, positive $q_i$, coprimality with $4q_i$, and the tested equations. The extra sign and size conditions in the motivating setup are unnecessary here.

At $98641$, the three rows with $q=17$ give remainders $0,0,0$ for the norm modulo their offsets. Cross products modulo $36$ give $0,6,12$ and squares give $9,0,28$. The bound is tight. Keeping just rows one and three would invalidate the conclusion that some square passes.

## [SmallComplement](../../ESC/SmallComplement.lean) · `943eb1622436`

For prime $p\equiv1\pmod{24}$, $0<s<p$, $p+s=4qW$ and negative Jacobi sign of $q$ at $p$, the norm forces positive sign of $k\ell$ at $s$. Transfer of $k$ works even when $k\nmid W$ because $k\mid W^2$ splits into two factors dividing $W$. Positive sign of $k$ at $p$ then gives positive sign of $\ell$ at $s$. As $s\equiv3\pmod4$, this gives $s\equiv7\pmod8$ for $\ell=2$ or $s\equiv2\pmod3$ for $\ell=3$. In each case $\ell\mid qW$. Excluding $\ell\mid q$ and $\ell\mid k$ makes $k\ell\mid W^2$ follow.

I checked the following rows independently. Each has negative sign of $q$ and positive sign of $k$ at $p$, $k\mid W^2$, $k\ell\le W$ and integral norm quotient. The last two show why relaxing the hypotheses can break this particular diagonal inference.

| $p$ | $q$ | $W$ | $s$ | $k$ | $\ell$ | $(p^2+4qk\ell)/s$ | $W^2\bmod k\ell$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 98641 | 17 | 1452 | 95 | 9 | 2 | 102421559 | 0 |
| 2689 | 29 | 30 | 791 | 4 | 3 | 9143 | 0 |
| 1129 | 17 | 18 | 95 | 4 | 2 | 13423 | 4 |
| 1201 | 31 | 13 | 411 | 1 | 5 | 3511 | 4 |

## [RadixPair](../../ESC/RadixPair.lean) · `a6023d4a0bcf`

The first step when $3\nmid s$ uses CRT. If the base sum misses modulo three, its two nonzero terms agree there, while $x,y$ have opposite residues. The hypothesis $3s\nmid x-y$ excludes truncated natural subtraction. The later steps use [ThreeLift.digit](../../ESC/ThreeLift.lean). The lifted pair needs the coefficient and $mn$ prime to three and a chain of actual factors. Each stage spends a factor once on each side independently. In `offset`, $3\mid t$, $3\nmid p$ and the row equation provide these units for either target. In `transpose` the pair has coefficient one and $q$ is absorbed into the divisor budget. This covers the ternary case only. The [larger-prime translation test](../ComponentsLogs.md) remains separate.

At $p=108649$ one has $1+p=53\cdot2050\equiv53\pmod{159}$. Both $67,14$ divide $938$ and their difference is $53$. The new pair gives $67+14p=159\cdot9567$. I independently checked the cleared equation with denominators $27202,422014663098,18588681$. The first step genuinely changes the pair.

All three bridges require a supply argument for the rows, complementary factors or base pairs they consume.

## [NormReroute](../../ESC/NormReroute.lean) · `762e90940ed2`

**Pass by source inspection.** For prime $p\equiv1\pmod4$, $0<s<p$, $p+s=4K$, the criterion preserves $s,D$ and permits the prime label to change. Writing $D=a^2d$ with $d$ squarefree forces $K=adw$ by $D\mid K^2$. Cancellation modulo $s$ is valid since $s$ is coprime to $4K$. It gives $s\mid4w^2d+1$, so [typeI_sign](../../ESC/Remaining.lean#L71) supplies a negative prime factor of $d$ via [negative_prime](../../ESC/GlobalII.lean#L22). The induced $v$ need not be small. For $\ell=2,3$, `single` drops the coprimality requirement on the original multiplier when $p\equiv1\pmod{24}$ and its sign is negative. I independently checked [the controls](ComponentsControls.md) by iterating offsets then divisors of $K$ at 2521, recovering 1439 negative trials, three hits and feasible-label gcds $19,47,326$ in table order. The $3m$ argument passes both the coprimality and proper-divisor cases. Direct enumeration at 1201 reproduces all five supports and the hit at 23. The theorem still requires an actual norm divisor satisfying the square condition.
