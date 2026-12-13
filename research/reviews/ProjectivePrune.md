# Independent review of private prime elimination

**Pass for the projective rows.** I ran [projective_prune.py](../../scripts/projective_prune.py) at SHA-256 prefix `5d61e6b08deb` on the [projective span](../AllColumns.md) inputs. This review and the tests below are outside Lean.

## Hypotheses and arithmetic

Use one prime $p\equiv1\bmod4$ throughout. The direct row has $4K=p+t$ with $0<t<p$, and the reciprocal row has $4K=pt+1$ with $t>0$. In both $t\equiv3\bmod4$. If $q\mid K$ is prime then $t$ is a unit modulo $4q$. Indeed in a direct row $q\le K<p$, so $t\equiv-p$ is a unit. In a reciprocal row $pt\equiv-1$ suffices.

If another row at $u$ contains $q$, substitution gives $u\equiv t\bmod4q$ for a row of the same type, or $ut\equiv1\bmod4q$ across types. The modulus includes the full factor four also for $q=2$. In $[3,Y]$, the strict inequality $4q>Y-3$ excludes any other same-type row. The least positive inverse of $t$ modulo $4q$ is $3\bmod4$, hence already at least 3. Its next representative exceeds $Y$. So looking for the inverse on the other side is sufficient. An omitted row with only zero projected columns cannot cancel any prime coordinate. The actual maximum offset after omitting such rows can safely replace $Y$.

## Why the local elimination is exact

Use the target in the same prime coordinates as the columns after deleting free primes. The control's target avoids the free set. For each row, project onto the primes certified private and absent from the target. The projection commutes with symmetric difference. The algorithm carries the full column alongside this projection. Its local pivots have independent projections by their distinct largest prime indices. The remaining columns have zero projection and generate the entire kernel on the row span, by elementary column operations. Across rows, each pivot projection vanishes on every other row. Consequently no nonzero combination of the saved pivots can occur after elimination in a representation of the target. This argument does not delete a whole relation merely because an original factor was private.

I checked the stronger rank identity with an independent integer bit mask implementation pivoting on the **least** set bit. In 1,800 tests the original rank equalled residual rank plus the reported number of pivots, both before and after adjoining the target. Adjoining the residual columns to the raw list never increased rank. I used every prime $p\equiv1\bmod4$ below 500 plus 14401, the four offsets 31, 319, 355, 359 and the full list, the two hardcoded free sets, and targets $\{11\},\{13,23\},\varnothing,\{\max(11,p)\}$. The tests share the repository's cell generator and prime factorization. They check elimination on these inputs without testing generator completeness.

At $14401$ and target $\{11\}$, a positive result occurs exactly at the last two tested limits for either free set. Each slash separates the unprojected and four-free-prime cases.

| Limit | Original rank | Private pivots | Residual rank |
|---:|---:|---:|---:|
| 31 | 19 / 17 | 17 | 2 / 0 |
| 319 | 54 / 50 | 38 | 16 / 12 |
| 355 | 56 / 52 | 39 | 17 / 13 |
| 359 | 58 / 54 | 39 | 19 / 15 |
| 51839999 | 263 / 259 | 0 | 263 / 259 |

## Stronger test once all rows are known

The arithmetic test can miss genuinely private primes when the offset interval is large. For an already materialized array, collect the set of row keys $(t,\text{side})$ containing each prime in **any projected column**. Declare every prime outside the target that appears in exactly one row private to that row. The same proof applies without an offset bound. On the complete list at 14401 I found 214 such primes and 202 independent pivots in either experiment. For each row I eliminated by largest private prime as in the script and retained the distinct nonzero residual columns. The counts were 114 and 90, down from 321 and 294. These residual counts describe the chosen elimination order. Only the ranks are intrinsic. This calculation does not generate any additional cells or imply the target is always present.
