# December 12 tools for the missing divisor

[Queue](../WORKQUEUE.md) · [All 18 papers in the two releases](OpenAIReview.md) · [Official release history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) · [Independent review of local Lean](reviews/ComponentsLean.md)

**The most useful change is to let the prime factor change while keeping the norm and offset fixed.** The tensor argument prompted a check of how much divisibility a row actually needs. The sign argument then recovered one factor for free. Testing a proposed obstruction at 2521 revealed a third way to meet the condition by redistributing the factors. None of these steps supplies the required divisor at every input.

## Fixed norm, variable prime

Let $p\equiv1\bmod4$ be prime, $0<s<p$ and $p+s=4K$. For positive $D$, [NormReroute.criterion](../ESC/NormReroute.lean) proves the equivalence
$$
\begin{aligned}
&D\mid K^2,\qquad s\mid p^2+4D\\
&\iff\quad \exists\, h,W',v',r\text{ with } h\text{ prime},\ (h/p)=-1,\\
&\hspace{36mm}K=hW',\quad D=hv',\quad (W')^2=rv',\quad s\mid4hr+1.
\end{aligned}
$$
Here $(h/p)$ denotes the Legendre symbol. Write $D=a^2d$ with $d$ squarefree. The first divisibility implies $K=adw$. Reducing the second modulo $s$ and cancelling units gives $s\mid4w^2d+1$. Thus the sign of $d$ at $p$ is negative. Choose any negative prime factor $h$ of $d$. The [independent argument](reviews/ComponentsControls.md) characterizes all feasible labels by a gcd.

Start with a trial $K=qW$ and $D=qv$. The old condition $v\mid W^2$ keeps $q$ fixed. Allowing $h$ to change gives the exact condition **$v\mid qW^2$**. This may change which of $v',r$ is small. The same module proves that for a negative trial multiplier $q$, possibly composite, $p\equiv1\bmod24$ and $v=2$ or $3$, the norm divisor alone suffices on this row. If $v\mid q$ the extra factor is present. Otherwise [SmallComplement](../ESC/SmallComplement.lean) forces $v\mid W$ by sign transfer. That file also handles $v=k\ell$ when $\ell=2,3$, $\ell\nmid qk$, $k\mid W^2$ and $(k/p)=1$.

* **A failed test becomes a hit.** For $p=2521$, $q=38$, $W=27$, $s=1583$, $v=2$, the original test fails. With $K=1026$ and $D=76$ unchanged, take $h=19$, $W'=54$, $v'=4$, $r=729$. Indeed $4\cdot19\cdot729+1=35\cdot1583$. The [Lean example](../ESC/NormReroute.lean) verifies failure, existence of a route and a solution. The [complete short enumeration](reviews/ComponentsControls.md) finds three norm hits for negative multipliers and $v=1,2,3$. All three miss the original test and all three can be recovered. A prime-only initial search loses them.
* **Several rows can force a hit.** [PlacePacking](../ESC/PlacePacking.lean) proves that at most $\omega(m)$ indices can fail $m\mid W_i^2$ when $m\mid W_i W_j$ at all distinct indices. Each failure uses a different prime. Its forcing theorem permits different trial multipliers and any implication $m\mid x^2\Rightarrow v\mid x^2$. For $v=36$ it uses $m=6$. At $p=98641$ precisely one of three rows succeeds. On paper one can also use $K_i$ in place of $W_i$ at a common $D$ and then extract the prime as above.
* **One more digit can complete a pair.** [RadixPair](../ESC/RadixPair.lean) extends [ThreeLift](../ESC/ThreeLift.lean) to start even when $3\nmid s$. Two spare divisors equal modulo $s$ but different modulo $3s$ let a pair lift from $s$ to $3s$ under the stated unit and factor hypotheses. It accepts either target $-q,-p$ on the offset row, or a pair with target $-1$ after putting $q$ outside the transposed row. At $108649$ the base pair $(1,1)$ at 53 lifts to $(67,14)$ at 159. Using only moduli $3m$ with $m\mid p+1$ fails at [1201](reviews/ComponentsControls.md).

The examples test implications. They admit solutions and do not instantiate a prime failing the complete Type II searches.

## What each manuscript contributes

Each first-column link gives the primary source locations, exact hypotheses and derivation. The last column links a separate agent's adversarial review. The descriptions concern applications here. External statements remain outside the local Lean dependency graph.

| December 12 manuscript | Component tested against the divisor problem | Result and review |
|---|---|---|
| [Arithmetic tensor geometry](ComponentsTensor.md) | Detect a nonzero minor by its unique term of lowest valuation. | [Rank-one specialization](reviews/ComponentsTensor.md) checked locally. No uniform source of compatible rows. |
| [Adelic comparison for tensors and Hodge filtrations](ComponentsTensor.md) | Keep one matrix and the same indices across all primes. | [Distinct deficient primes](reviews/ComponentsTensor.md) give a count. The geometric gap and global height estimates are missing. |
| [Schanuel](ComponentsLogs.md) | Compare translations of two targets using the same factors. | [Dense orbits](reviews/ComponentsLogs.md) would allow arbitrary return times. Here the factors must fit one integer. |
| [p-adic Schanuel](ComponentsLogs.md) | Separate the low residue from the last digit of a principal unit. | [Two-target lifting](reviews/ComponentsLogs.md) on paper for primes at least five. Actual allocated factors are essential. |
| [Leopoldt and Gross–Kuz’min](ComponentsLogs.md) | Test the kernel and rank of local logarithms in the rotation field. | [Rank over the local field](reviews/ComponentsLogs.md) cannot bound the needed integral coefficients. Keep the residue data. |
| [Monodromy and algebraic relations among periods](ComponentsPeriods.md) | Separate a proper span from finite index using characters. | [Coset occupancy](reviews/ComponentsPeriods.md) gives a finite criterion. The indicator of actual divisors can be sparse. |
| [Mumford–Tate](ComponentsPeriods.md) | Act on both entries of a tuple simultaneously. | [Odd relation](reviews/ComponentsPeriods.md) between $-q,-p$ lowers the occupancy needed to force a hit. |
| [Algebraic independence of odd zeta values](ComponentsPeriods.md) | Separate a proper invariant subgroup by characters. | [Finite quotient test](reviews/ComponentsPeriods.md) identifies the orbit exactly. Independence cannot create absent support. |
| [abc](ComponentsHeights.md) | Apply the moving binary form estimate to a product of norms. | [Growing-list obstruction](reviews/ComponentsHeights.md) for varying seeds. The constants depend on degree and coefficient height. |
| [Vojta and strong Bombieri–Lang](ComponentsHeights.md) | Put the varying label in the input point while keeping the boundary fixed. | [Large joint radical](reviews/ComponentsHeights.md) can coexist with misses. Varying the excluded primes changes the base ring. |
| [Effective Zilber–Pink](ComponentsZP.md) | Compute special-closure dimensions of the normalized incidence surface. | [Rank obstruction](reviews/ComponentsZP.md) on paper. Successful reflected trials under full Type II exclusion have rank four in these coordinates, using Mihăilescu's theorem. |
| [Extended RH for Dedekind zeta functions](ComponentsERH.md) | Under **Dirichlet GRH**, find small prime factors shared by rotations and select compatible prime offsets. | [Uniform paper selection](reviews/ComponentsERH.md) works for unrestricted lifts. Nearly all selected offsets still miss, even with both required square signs. |

## Source and verification boundary

Compared [PR 8](https://github.com/openai/math/pull/8) at [0a7d702](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) with its [first parent](https://github.com/openai/math/commit/231fff3d84657fd4e36282e32c099d048bbe6b68). The twelve December 11 filenames belong to the December 12 release. The tree for [EgyptianFractions](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions) has the same Git object ID at both revisions, `b8999a230cf8f44ad6fc6e030f37b37f99adfee8`. Three new files immediately under NumberTheory were particularly relevant.

* [ModularRescaling](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ModularRescaling.lean) controls the carry in floor rescaling. An approximate residue would be insufficient here.
* [ModulusFactorization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ModulusFactorization.lean) retains the low residue and high quotient, including when the moduli share a prime. This motivated checking the two cases of the first ternary digit.
* [RadixEnumeration.plan](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/RadixEnumeration.lean) splits the digits into successive blocks. Its enumeration does not certify divisibility of a product of choices. Our chain spends a real factor at each step.

We inspected statements, arguments and source, including the published Comparator scopes for [382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md), [383](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md) and [384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md). We did not replay the upstream project. Local proofs are independent and use no new axioms. The general tensor, comparison, monodromy and Mumford–Tate results lie outside the stated Comparator scope. A challenge declaration, a library proof and a locally replayed theorem give different levels of evidence.

## How the choice of trial multiplier changes the search

For fixed $K,D$, put $g=\gcd(K,D)$, $w=K/g$, $u=D/g$. This gives the **least possible trial complement** because any multiplier dividing both $K,D$ divides $g$. It need not be a feasible final prime. Since $(u,w)=1$, on the same short row
$$
D\mid K^2\iff u\mid g,\qquad s\mid p^2+4D\iff s\mid pw+u.
$$
For the second equivalence use $p\equiv4gw\bmod s$ and cancel $4g$. With $g=du$ this recovers $4duw=p+s$ in [the original Type I coordinates](Remaining.md). This normalization is a way of recognizing previously missed trials. The existence question is unchanged.

At $p=21079081$, fix the least nonresidue $E=31$ and both primitive roots $U$ of $U^2+5E^2\equiv0\bmod p$. Let $f$ range over $E,|2E\pm U|,|2E\pm3U|$. Take every negative divisor $b$ of each $f$ (negative refers to the character), and all initial multipliers $q=b,2b,3b$ with $2q<p$. **Every one of the 106 distinct multipliers misses at all three trial values $v=1,2,3$.** [Integer enumeration](../scripts/norm_reroute.py) and [independent factorization](reviews/ComponentsControls.md#restricted-multipliers-at-21079081) agree.

Yet for $s=107$, $K=5269797$, $D=1971$, one gets $g=657$, $w=8021$, $u=3$. The multiplier $657$ is outside this list, while $73$ belongs to it. At $657$ the diagonal fails since $3\nmid8021^2$, and $3\mid657$ supplies the missing factor. Switching to prime $73$ gives $v'=27$ and $r=193009323$. This recovers the [earlier solution](NormRotation.md) with the same norm. It rules out the joint restriction only before imposing full Type II exclusion.

**Next test on paper.** For $U=9475737$, $n=(U^2+5E^2)/p=4259654$, this hit also satisfies $73\mid3U-2E$ and $107=\gcd(U-E,p^2+4D)$. For any odd $s\mid U-E$ with $(n,s)=1$, the norm condition is equivalent to $s\mid9E^4+Dn^2$ by reducing $np\equiv6E^2$ and squaring. Test whether a common factor can be constructed together with the residue $s\equiv-p\bmod4q$ before knowing the hit. This is a lead from one example. At $2521$, neither root satisfies $1583\mid U\pm E$, so this particular choice of linear form is optional.
