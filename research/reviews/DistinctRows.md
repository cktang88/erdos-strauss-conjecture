# Review of two marked positions

**December 12, 2026 UTC.** I checked [DistinctRows.lean](../../ESC/DistinctRows.lean) and [the argument](../DistinctRows.md) at SHA-256 prefixes `7695c5949f7a` and `c0b98ef06512`. **No gap found.** Lean checked all ten public theorems with axioms contained in `propext`, `Classical.choice`, `Quot.sound`. The count in a block of $q^2$ is a paper consequence.

## Sources and scope

I read [Dahan's proposition and following remark](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3239-L3255), [Pasky's sign transfer](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md#L94-L105) and [Newton's record](https://doi.org/10.5281/zenodo.23760689). Dahan explicitly gives the common negative factor obstruction and a solution. The proof of `shared` also reaches the concrete test `QuickII`. For this implication the offset need not be coprime to $p$. The negative sign excludes $q=p$ and the six classes give $q\ge11$.

Writing $t=4i+3$, a shared mark would give $q\mid p^2-1$ by subtraction. Reciprocity gives $(p/q)=-1$, ruling out $q\mid p-1$, so $p\equiv-1\pmod q$ and $q\equiv3\pmod4$. The hypotheses of [the linear Type II transfer](../../ESC/Linear.lean) hold with $a=u=1$ and $y=q$. Thus complete Type II failure indeed excludes coincidence. The two unit slopes give unique classes modulo $q$, and translating by $A$ identifies each with a single representative in $[A,A+q)$. Their actual offsets have period $4q$. The block may extend past the cutoff for either solution search.

## Gap and endpoints

For one mark from each row, reducing $(p+t_i)t_j-(pt_j+1)$ gives $t_it_j\equiv1\pmod{4q}$. The exact integer identity
$$
(2(i+j)+3)^2=t_it_j+4(i-j)^2
$$
handles both possible orders, including equality. Its square has nonnegative Jacobi symbol. Neither this implication nor the adjacency restriction needs failure of `QuickII`. The two positions must come from different rows for this product calculation.

For an odd prime $q$ as in the note, the zero case can be characterized exactly. Modulo $q$ the midpoint is $-(p+p^{-1})/2$, so $J(4h^2+1,q)=0$ precisely when $q\mid p^2+1$. In that case Euler's criterion gives $-1=(p/q)=(-1)^{(q-1)/4}$, hence $q\equiv5\pmod8$. This is consistent with the numerical example. I checked the indices and values independently.

| $p,q$ | $i,j$ | $X_i,K_j$ | $J(4h^2+1,q)$ |
|---|---|---|---:|
| 1201, 13 | 11, 7 | 312, 9308 | 0 |
| 1201, 11 | 7, 6 | 308, 8107 | 1 |
| 7561, 19 | 9, 9 | 1900, 73720 | 1 |

## Second factors

In a $q^2$ block there are $q$ hits modulo $q$ on the reciprocal row and exactly one modulo $q^2$. At each of the other $q-1$ hits the cofactor has negative character because $4K_j\equiv1\pmod p$. No second factor can equal $q$ there. A second prime can recur within this longer block. At $p=1201,q=17$, both $K_{17}=17\cdot11\cdot114$ and $K_{204}=17\cdot11\cdot1315$ have valuation one at 17. Both 11 and 17 are negative modulo $p$. The marks are 11 steps apart in the progression of multiples of 17. This is compatible with [separation on shorter intervals](../SecondPrime.md), where the least nonresidue is 11. Distinct prime positions alone supply no opposite pair.
