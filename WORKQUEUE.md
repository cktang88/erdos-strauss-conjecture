# Ranked work queue

Updated December 13, 2026, Chicago. [State](STATE.md) · [Exact implication](ESC/DyadicSupport.lean) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Strategy assessment

**Open.** At a prime $p=4M+1$ in the six Mordell classes assume [QuickII](research/Remaining.md) fails. The exact target is now $4C(ga,gb)=g^2$ with $g,a,b>0$, where $C(x,y)=xy-(p\bmod x)y-(p\bmod y)x$. The [unscaled formulation](research/RemainderPair.md) is equivalent under these exclusions. Any other construction of a solution under the exclusions also closes the goal.

**Priority decision.** Try to span the square class of the least nonresidue $N$ using [projective pairs](research/ProjectiveTensor.md). A solution follows from an explicit product. No construction yet supplies it at an arbitrary residual prime. The [example at 14401](research/AllColumns.md) requires different offsets. There are two cautions. It has Type II solutions, and its displayed three columns include a direct opposite pair. Under the actual exclusion any direct pair of divisors of $X=(p+t)/4$ must have equal orientation. Indeed $t\mid a+b$ would give $r=aX/b\mid X^2$ and $t\mid X+r$, triggering [transfer](research/Transfer.md). Direct pairs can still cancel unwanted prime coordinates. The [minimal separator at 8761](research/NeutralSpan.md) defeats a uniform least-nonresidue claim after deleting direct opposite pairs without using any further consequence of QuickII failure. The new priority is to exploit missing arithmetic restrictions on the separating sign.

## Ranked next assignments

| Rank | Goal | First mathematical test and stopping rule |
|---|---|---|
| 1 | Eliminate the [separating sign](research/NeutralSpan.md) using actual arithmetic. | Keep direct equal and reciprocal projective pairs. Write $\nu$ for prime exponent parity. Include all primes below $N$ and the **whole products** $p+4j$ for $1\le j<N$. Their true signs are positive. Seek a combination equal to $\nu(N)$. At 8761 only $p+40$ is needed to repair the displayed failure. Try to show that any assignment negative at $N$ and positive on these columns forces a QuickII hit. Do not give individual factors of the added products a free positive sign. |
| 2 | Create the first nontrivial column containing $N$. | Both possible first offsets can be [nearly $4N$](research/reviews/ProjectiveTensor.md). Keep their translates by $4N$. For a primitive pair $a<b$ in a reciprocal row write $4abd=pt+1$, $kt=b\pm a$. [AllColumns](ESC/AllColumns.lean) gives $2adk<p$ and $(4adk-p)b=k\pm pa$. Analyze $N\mid a$ and $N\mid b$ separately, including the parity of its valuation. Merely placing $N$ in $K$ is insufficient. |
| 3 | Link columns without assigning orientations first. | For shared primes $q$ use $4q\mid t-u$ within a row type and $4q\mid tu-1$ across types. Cancel [private coordinates](research/reviews/ProjectivePrune.md) within each row. For remaining columns of weight two take edges between primes and use a fixed vertex for weight one. A path from $N$ to that vertex would suffice. Study when higher weights can be reduced by sharing factors. Stop if the edge generator needs an opposite orientation as input. |
| 4 | Find a construction that escapes [short-link avoidance](research/reviews/ShortAvoidance.md). | The [complete generator](scripts/projective_span.py) can disprove a conjectured restriction. At 14401, dropping all direct opposite pairs still allows $(1,106)$ direct at 15 and $(1,46),(1,14257),(368,2959)$ reciprocal at $15,99,3327$ with product $11\cdot2623288^2$. At 7257721 the [two-cell proof](ESC/ShortLink.lean) succeeds despite the prescribed coefficient failure. Seek a mechanism forcing a negative target via several shared factors or an offset depending on $p$ beyond the least nonresidue. A single shared prime with an offset cutoff depending on $N$ alone is inadequate in the specified template. |
| 5 | Build a solution by the [square-gap strip](research/DyadicSupport.md) if the target is too rigid. | For $a+b=mu$, $m\equiv3\bmod4$, force $(p\bmod4ua)b+(p\bmod4ub)a$ strictly between $4uab-5u$ and $4uab+3u$. Vary the sum or use floor discontinuities. A fixed-sum constant-quotient path jumps over the target. The [one-cross criterion](research/PivotPath.md) requires full prime-power precision on one side. |
| 6 | Produce another nonresidue target before inspecting cells. | Use the [shifted norm](research/NormDescent.md) and [inert-prime alternative](research/reviews/NormDescent.md) to get a prescribed negative class. Try its squarefree part in the same projected array. The sign hypothesis on $x$ remains essential to the checked mixed-coordinate construction. The candidate does not guarantee a norm hit. |

## Completed and reviewed

| Work | Decision |
|---|---|
| [Least-target obstruction](research/NeutralSpan.md) and [referee](research/reviews/NeutralSpan.md) | The 8761 separator has eleven negative primes. The two necessary deletions and the complete calculation are outside Lean. Retire the unconditional restricted rule. |
| [Projection](research/ProjectiveTensor.md) and [complete columns](research/AllColumns.md) | Lean checks the product rule, normalization, reciprocal formulas and concrete certificates. Two independent finite calculations separate one, two and three offsets. The least-nonresidue spanning claim remains open. |
| [Two-row criterion](research/DualWindow.md) and [classification](research/reviews/DualClassification.md) | Retire simultaneous universal coverage with the same $G$ as an unbounded strategy. Only eleven offsets and twenty pairs qualify. The window test for selected factors remains useful. |
| [Variable index](research/VariableCenter.md) and [isolated Farey lift](research/FareyTransfer.md) | At 297049 all indices dividing $M$ miss both rows. The infinite family uses Dickson. The separate sieve argument isolates a lift in arbitrarily long windows. Avoid assuming local propagation. |
| [Scaled gap](research/DyadicSupport.md), [prime-power pivot](research/PivotPath.md) and [norm](research/NormDescent.md) | Checked sufficient constructions and a top-level equivalence. The [scale inverse](research/reviews/DyadicSupport.md) explains why common scaling cannot repair a nonmatch. |
| [Shared signs](research/SharedLabel.md) and [review](research/reviews/SharedLabel.md) | Lean verifies the common assignment, cycle, determinant and bit test. Paper application of OpenAI's modular bound with an interpolation improvement. |
| [Pivot test](research/TensorHeight.md) and [two levels](research/FareyPath.md) | Lean gives path forcing and exact Type II exclusions. Existence of the path remains open. |
| [Fixed determinant](research/MarkedSpectrum.md) and [finite places](research/AdelicPair.md) | Retire unrestricted multiplicative compression. The actual two-pair block at 3529 retains full rate but misses. |
| [Both orientations](research/ForbiddenPair.md) and [offset 31](research/InverseCenter.md) | Checked determinant-one exclusions and a pointwise solution family for any nonresidue factor of the prescribed cofactor. |
| [Remainder pair](research/RemainderPair.md) and [review](research/reviews/RemainderPair.md) | Lean equivalent under Type II exclusion. The $a\le14,c\le2$ rule fails at 991201. Normalization and control examples are outside Lean. |
| [Numerator](research/Numerator.md) and [unrestricted rows](research/reviews/FreeRow.md) | Lean proves a single divisor test for $A/p$ at every coprime numerator. The diagonal $q=p$ recovers Type II only as a divisor test. |
| [Short reflection](research/ReflectMark.md) and [least prime](research/LeastSupplier.md) | Exact reflected orientation in Lean. Independent triples show opposite exponent requirements at 2521 and 196081. |
| [Forced divisor](research/WordMove.md) and [joint windows](research/JointRow.md) | Lean gives actual solutions under factor hypotheses. Six factors in the stated classes can miss. The cofactor refinement is on paper. |
| [Retaining a prime](research/CarryPrime.md) | A successful one-copy label cannot contain either whole initial value. Both can be prime at 1009 with $q=43$. |
| [Frozen places](research/PrimeSupply.md) | Reviewed paper obstruction using polynomial families. Lean checks the height lemmas only. |
| [Common row](research/SquareRow.md) and [short form](research/ResidualMark.md) | Both equivalent to the full conjecture in Lean. The one-copy variant is sufficient. No uniform choice of prime established. |
| [Least target](research/Minimum.md) and [unique label](research/UniqueMark.md) | Vieta descent rules out two positive labels at the same divisor. The [interval of all targets](research/reviews/Minimum.md) remains on paper. |
| [Moving a mark](research/Move.md) and [replacing a factor](research/Reuse.md) | A unit error can cost a quadratic increase. Bounded replacements can fail at all positive multiples with bounded shifts, even for solvable primes. |
| [Two signs](research/DoubleSign.md) and [global profile](research/GlobalMark.md) | Exact overlap checked. Arbitrarily many wrong suppliers and the simultaneous profinite obstruction are paper results. |
| [Shared norm](research/ParityMove.md) | Lean forces an ordered pair given full coverage of the allowed classes by a shared divisor. That coverage remains an assumption. |
| [Two moduli](research/TwoModuli.md), [extension](research/reviews/TwoModuliExtension.md) | Separate cofactors still leave a positive proportion on the starting progressions for actual lifts with $m\le C\ell^\delta$, $\delta<1/2$, on paper. Drop this as a standalone strategy. This gives no density estimate in Core. |
| [Exceptional surface](research/reviews/SurfaceDescent.md) | Lean constructs an unbounded Pell family at 7. Composite labels may have mixed orientations. No primality theorem. |
| [Changing coefficient](research/reviews/VariableForm.md) | Coupled negative primes can be forced with a split seed. Their signs do not force the right divisor. |
| [Slope cover](research/reviews/GlobalCover.md) | The capacity estimate can be sharp. Further use needs a reason prime factors cannot be assigned independently. |
| [Rational escape](research/reviews/FiniteEscape.md) | Schinzel H obstructs every fixed menu of rational denominators. The affine case uses Dickson. Lean checks arithmetic parts only. |
| [Joint moments](research/reviews/PointwiseMoment.md) | A positive majorant on the whole unit period pays for the square obstruction. The paper argument leaves room for signed cancellation using the actual primes. |
| [Splitting](research/reviews/SplitPrime.md) | Lean supplies candidates at every prime 1 modulo 8, yet 225289 defeats all square coefficients. No more square-class cutoff runs. |
| [Origins](research/reviews/Origins.md), [exchange](research/reviews/Exchange.md) | Both branches now start at smaller nonsquares in Lean. The intermediate $N$ need not decrease. The smaller source retains the ordered pair. |
| [Sparse places](research/reviews/SparsePlaces.md), [Cartesian product](research/reviews/LocalProduct.md) | Building on Pasky, a paper construction gives independent positive-dimensional choices at every place with all seven families missed. It is not a counterexample over the integers. |

## Previous norm round

| Reviewed work | What changed |
|---|---|
| [Lists](research/reviews/ExceptionLists.md), [arithmetic](research/reviews/ElevenBranch.md) | Lean handles all multiplicities, including arbitrary neutral factors and odd repetitions of 23. The equivalence leaves two prime classes. |
| [Type II transfers](research/reviews/ElevenRescue.md), [cofactor limit](research/reviews/RootLimit.md) | Both roots handled at 89 and 37 under different hypotheses. Of 2,182 fixed norm misses below $10^9$, the five Lean tests apply to 73. All 15 families can survive offsets 19 and 23. One example lies beyond the survey. |
| [Prime parity](research/reviews/NormParity.md), [general parity](research/reviews/AllParity.md) | Distinct classes and a unit filter recover the full norm criterion. The conjecture uses the original size and sign conditions. |
| [Chains](research/reviews/NormChain.md), [translation](research/reviews/NormSwitch.md) | Under Core and failure of First, no three matching divisors form a strict chain and at $u=1$ no two do. This says nothing on a miss. Translation with a common divisor is exact. The obstruction from large radicals for fixed lists assumes Schinzel H. |
| [Sparse inverse hits](research/reviews/InverseSum.md) | The paper estimate gives relative density zero among primes for primitive ordered short hits with $du\le(\log X)^\kappa$ on $(X,2X]$ for $0<\kappa<2\log 2-1$. No claim about density inside Core. |

## December release follow-up

| Independent reviews | What changed |
|---|---|
| [Norm criterion](research/reviews/NormDivisor.md), [choice growth](research/reviews/Toggle.md), [arithmetic realization](research/reviews/NormGrowth.md), [survey](research/reviews/SafePrime.md) | Lean decodes any target divisor, enforces the joint factor budget and proves a sufficient growth theorem. The list and parity criterion from that round are now proved in Lean above. Six safe primes found matches at 592 of 1,732 inputs. |
| [Inverse rectangle](research/reviews/Dedekind.md), [offset gaps](research/reviews/Periods.md), [optimal Mordell cutoff](research/reviews/Seven.md), [equivalence](research/reviews/Frontier.md) | Lean checks the arithmetic of the rectangle and the strict $+8$ bound, with a counterexample to $+9$ under the local hypotheses. The stronger $+11$ result for the full branch and the analytic pair count are on paper. |
| [Heights](research/reviews/Heights.md), [tensor](research/reviews/ArithmeticTensor.md) | Conditional affine escape and a checked obstruction to separate label permutations. |
| [Orientation](research/reviews/LargeGLean.md), [window](research/reviews/GWindow.md), [indices](research/reviews/GIndex.md), [sweep](research/reviews/Sweep.md) | Five choices, direct least inverse residues, exact cofactor and exclusion of the zero index at the first four marks. |

## Earlier December 12 work

| Reviews | Outcome |
|---|---|
| [Unitary normalization](research/reviews/Unitary.md), [small roots](research/reviews/SmallRoot.md), [two occurrences](research/reviews/Encounter.md), [size bound](research/reviews/PrimeBound.md) | Exact criteria and restricted search, including overlapping factors at 11. At 7561 the same negative prime can be required twice. The cutoff constant 44 cannot be increased to 45 under the local hit hypotheses. |
| [Escapes](research/reviews/Avoid.md), [fresh-factor barrier](research/reviews/FreshBarrier.md), [switches](research/reviews/Switch.md), [external inputs](research/reviews/OpenAITransfer.md) | At least 27 distinct negative primes of size at least 127 per 127 indices. Neither factor count nor radical size forces the target. |
| [Mixing](research/reviews/Mixing.md), [tensor](research/reviews/Tensor.md), [CRT](research/reviews/Fiber.md), [cosets](research/reviews/Cosets.md) | CRT adds 183 inputs in the finite survey. The full family of nontrivial coset excess tests still has a complete miss under the stated local restrictions. |
| [Signed sums](research/reviews/LogScore.md), [lifting](research/reviews/ThreeLift.md) | Explicit conditional injection for ordered prime pairs and unconditional three-adic digit correction. Each needs a starting condition. |
| [Large supplied prime](research/reviews/LargeG.md) | Adeel's general enumeration at $q>6t$ leaves only the inverse orientation with $e=t$. Independent check on 11,465 pairs. The local corollary is on paper. |
| [Dual factor](research/reviews/DualFactor.md), [sieve review](research/reviews/DualSieve.md) | At $t\ge19$ the exact local bound $12z\le(t-1)(t-9)$ is checked, with equality at $t=67$. Sharpness at arbitrarily large offsets is a separate paper argument. |

## Earlier outcomes

| Reviews | Conclusion |
|---|---|
| [Root ordering](research/reviews/Leaves.md), [negative prime choice](research/reviews/Negative.md), [two positions](research/reviews/DistinctRows.md) | Two exact reductions. Equal offsets are excluded under the Type II failure hypothesis. At 2521 neither negative-prime row works with 11. |
| [Small offsets](research/reviews/SmallK.md), [prefix](research/reviews/Prefix.md), [large reciprocal offset](research/reviews/LargeK.md) | Both exceptional patterns can occur locally at 534601. A common $4d^2$ cutoff fails at 1449001. For $p=2479801$ and $q=1069$ no earlier reciprocal hit or fixed hit replaces the one at 7602023 with that $q$. |
| [Second prime](research/reviews/SecondPrime.md), [links](research/reviews/Link.md), [proper cofactor](research/reviews/Crossing.md) | Distinct negative factors and transfers between indices exist. The proper cofactor construction covers an infinite progression. None forces the needed sum at every prime. |
| [Both residues](research/reviews/Change.md), [ratio union](research/reviews/Union.md) | The first possible multiplier for the specified two-coordinate change is 7. The ratio experiment found no union miss in its sample. |
| [Continued fractions](research/reviews/Continuant.md), [amplification](research/reviews/PointwiseScan.md) | Cyclic rotations do not generally preserve the numerator. Separate row symmetries allow too few outputs for the proposed amplification. The asymptotic arguments are on paper. |

## Previous round

| Investigations | Outcome and scope |
|---|---|
| [Blind spots](research/reviews/Blind.md), [neighbors](research/reviews/Neighbors.md), [two small coefficients](research/reviews/Five.md) | Retire the two signed rules plus exact divisors as a covering. The four misses all admit Type II at $(2,1)$. The extra rule has its own failures. |
| [Composite inputs](research/reviews/Composite.md) and [collisions](research/reviews/Collision.md) | Sharing terms requires extra divisibility. At 171292489 the first transfer has $L=98$. Successful windows can lack collisions even when earlier local tests fail. |
| [Two-denominator repair](research/reviews/Repair.md) | Up to the explicit size thresholds these repairs repeat Type II searches. Require a new source of witnesses before reopening. |
| [Coupled blocks](research/reviews/Coupled.md), [simultaneous nonresidues](research/reviews/GlobalII.md), [supplied factors](research/reviews/Supply.md) and [ratios](research/reviews/Ratio.md) | Prepared progressions force hits within each run of 19 in a prescribed interval. The preparation depends on the interval. At 12721 none of the eight supplied primes divides a denominator of any of the 40 solutions up to permutation. |
| [Inverse proof](research/reviews/InverseMordell.md), [complementary divisors](research/reviews/ComplementLift.md) and [decision script](research/reviews/Decide.md) | Exact disjunction for all Mordell primes. The Python arithmetic and storage bounds are paper results. No fixed cap on $g$ is justified. |
| [Normalization](research/reviews/Normalized.md), [Jacobi signs](research/reviews/JacobiRows.md) and [index symmetry](research/reviews/Index.md) | A positive $t$-step with $4g>p$ is redundant. A general fixed-coordinate replacement fails. |
| [Unit quotient](research/reviews/One.md) and [Lean bridge](research/reviews/OneLean.md) | Precisely Elsholtz–Tao Remark 2.5. Adjustable limits with $p+U+R<URT$ suffice for this family. The argument against fixed cutoffs assumes Dickson outside Lean. |

## Prior investigations

| Assignment | Outcome and decision |
|---|---|
| [Transport](research/reviews/Transport.md) | A move at 815809 succeeds across different pairs. At 12721 the local descent stalls above the minimum. Reopen only with starting data independent of a solution. |
| [Multiplier descent](research/reviews/Multipliers.md) | A prime cube supports a hit while its only eligible proper divisor admits no replacement. Drop descent along modulus divisibility alone. |
| [Lifting](research/reviews/Lift.md) | 1201 cannot be reached by retaining two terms from a smaller prime. Composite sources remain possible. |
| [Blocks](research/reviews/Blocks.md) | Neutral prime factors can be arbitrarily numerous. Track their effect on the target residues. |
| [Amplification](research/reviews/Amplify.md) | Directly transferable events at multiples repeat the same congruences. A single-term repair fails in the proved range. |
| [Adaptive shifts](research/reviews/Adaptive.md) | A prescribed finite list can miss in the paper argument. Full simultaneous avoidance in that construction uses Dickson. Lean checks only the local obstructions. |

The [first-product control](research/FirstPair.md) rules out deciding product 11 from the first eleven congruences and five offset failures. The factorial progression always yields Type II. At the least missing $q\equiv3\pmod4$, the orientation $(q,1)$ forces Type II. The other orientation requires a proper divisor. A single product is too restrictive as a stand-alone strategy.

## Checked results and retired shortcuts

| Evidence | Decision |
|---|---|
| [Equivalence](research/Distinct.md) and [completion](research/Completion.md) | A complete decision procedure at one prime is available. Universal success is open. |
| [Four Type I rows](research/Windows.md) and [fixed coefficient](research/Rank.md) | Use the proved adjustable bounds. Do not conflate outer indices with runtime. |
| [Reviewed cutoffs](research/reviews/PairBound.md) | The factor 22 cannot be raised to 23 for **every** linear witness using the six classes alone. The example passes Type II. |
| [Third Type II row](research/reviews/TwoShift.md) | Earlier two-row depth records can have very early third-row hits. The prime 166184929 first passes the old rows at 23 and the factor row at 1. |
| [Offsets 11 and 15](research/reviews/Fifteen.md) | Each exceptional pattern at 11 can survive through 19. A success at 15 always gives Type II at a Mordell prime. |
| [Least nonresidue](ESC/Least.lean) | At 2689, prescribing 13 fails even with the full coefficient range. The unconditional minimum-rank rule is false. |
| [Type II depth](research/TypeII.md) and [transposition](research/reviews/CrossShift.md) | Fixed simultaneous cutoffs fail at arbitrarily large solvable primes. At 2521 no certificate simply reverses. |
| [López](research/reviews/ClaimTest.md) | Comparable divisors suffice, but the shared cutoff from the unrestricted test fails for the restricted search at 2521. |
| [Auro Zera audit](research/reviews/Claims.md) | The fixed rectangle fails. The full Lean claim still depends on an extra axiom. Reopen if the source changes. |

For each assignment record the primary revision, hypotheses and exact scope. Have a different agent try to refute the result. Update [STATE.md](STATE.md) and this queue together when the proof target or the priority order changes.
