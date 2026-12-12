# Review of the coefficient search

December 12, 2026 UTC. Independent internal check of [Rank.lean](../../ESC/Rank.lean), [the search](../../scripts/rank_probe.py) and [the note](../Rank.md). I found no defect in the equivalence or in the four numerical examples. The examples remain computational. The formal statements concern the localization for any one proposed pair $a,s$.

## Scope and sources

I checked the [latest-version record for Kastoris](https://zenodo.org/api/records/24695011/versions/latest) and searched Zenodo, arXiv and GitHub for nonresidue results. [Kastoris](https://doi.org/10.5281/zenodo.24695011) considers exact denominator gcds, with an exceptional set allowed in the converse. [Bebeshin](https://doi.org/10.5281/zenodo.24618672) orders shifts $s\equiv3\pmod4$ by the character of $s$. Neither statistic can be substituted without proof for the increasing list of squarefree coefficient values $d$. The distinctions matter even at $175948081$, where rank three is the composite $62=2\cdot31$.

## Checking the bounds

From $p+s=4adu$ and $s<p$ we have $2adu<p$. The positive integer $a$ gives $1\le a^2$, hence $se\le(4d+1)a^2$. Multiplication by $4d^2u^2$ gives the required strict upper bound. If all of $s\ge S$, $e\ge E$, $u\ge U$ held, monotonicity would violate the size hypothesis even at equality. Thus all three cutoffs may be exclusive. The Lean reverse implication uses the exact equations. The extra divisibilities alone would not justify dropping the final candidate test.

I checked the second and third search rows by expanding

$$pe+1=4da(ue-a),\qquad p^2+4du^2=s(4du^2e-s-2p).$$

Both left sides are positive. An admissible $d$ satisfies $0<d<p/2$ for an odd prime, so the modular inverse of $p$ modulo $4d$ exists. Both first residues are nonzero. The script's nested integer square roots compute the fourth-root floor of $\lfloor((4d+1)p^2-1)/(64d^4)\rfloor$. Adding one handles exact fourth powers correctly. The third loop starts at the least $s\ge15$ in its progression and includes every possible such divisor below $p$. Its trial divisions are extra work beyond the stated count of outer indices.

Running Lean 4.36.0 on the module with `#print axioms` for both `ESC.fixedD_product` and `ESC.fixedD_windows_iff` gave only `propext`, `Classical.choice`, and `Quot.sound`.

## Independent enumeration

I used an exhaustive integer loop over $(a,u)$ in place of all three windows. For each positive $a$ with $2da<p$, put $q=4da$. The exact admissible range is

$$\left\lfloor\frac{p+14}{q}\right\rfloor+1\le u\le\left\lfloor\frac{2p-1}{q}\right\rfloor.$$

I counted each pair in this range and tested whether $(qa+1)\bmod(qu-p)=0$. The following counts are in order of increasing $d$. For these inputs the largest product $qa$ is less than $p^2/d$, comfortably within signed 64-bit arithmetic.

| $p$ | Coefficients | Pairs tested | Hits |
|---:|---|---|---|
| 2689 | 13, 17 | 283, 208 | 0, 1 |
| 7257721 | 37, 41 | 605184, 541613 | 0, 2 |
| 166184929 | 43, 47, 59 | 14803818, 13465307, 10566445 | 0, 0, 4 |
| 175948081 | 31, 37, 62 | 22286019, 18461721, 10651231 | 0, 0, 1 |

At $166184929$ the four $(a,u)$ pairs for $d=59$ are $(2,352087),(37,19037),(1129,785),(9389,75)$. Trial division verifies primality. Since $p\equiv1\pmod8$, 2 is a square. By reciprocity, checking $p$ against the squares modulo each odd prime through 59 gives nonsquares exactly at 43, 47 and 59. No composite below 59 has a nonresidue factor.

For an independent divisor check I trial-factored $x$, then multiplied the possible prime powers with exponents from zero through twice each valuation. At $166184929$ the first three $x$ values factor as $41546233$ (prime), $2\cdot23\cdot903179$ and $3\cdot5\cdot367\cdot7547$. Neither completion test works. Through index 22 all 150 dual and 1614 fixed divisors fail their respective Type II tests. At index 23 both $4842815$ and $356423135$ pass the second row. I reproduced all four first indices in the note. For $175948081$ both rows hit at index 18, and the script correctly returns its first row first.

Finally, I ran the documented four-input command and compared the localized test with the direct $(a,u)$ loop at the first six ranks for every residual prime below $10^5$. All 288 Boolean answers agreed, with 195 successes. The examples leave the hypothesis of complete Type II failure untested.
