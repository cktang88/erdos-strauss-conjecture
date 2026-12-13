# Ranked work queue

Updated December 12, 2026, Chicago. [State](STATE.md) · [Current implication](ESC/ElevenBranch.lean) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Strategy assessment

**Open.** Six assignments and independent reviews are complete. The [Lean split](ESC/ElevenBranch.lean) and [parity test](research/AllParity.md) describe what a proof still needs to force. No example satisfying [Core](ESC/Leaves.lean) is known here. The priority is to exploit complete Type II failure with **the actual factors at the same prime**. The transfer at 89 would have been lost by keeping only its residue 1 modulo 44.

* Stop raising the cutoff for [common moduli](research/RootLimit.md) with cofactors dividing 165. A finite bound and two independent computations leave only 89. The [new affine test](research/SharedHe.md) also has a finite obstruction when the entire witness divides the norm. Both arguments leave room to change the cofactor.
* Stop holding $d=11$ fixed on the early filters, inferring parity from subgroup size or using radical size alone. At [38523601](research/NormSwitch.md) even all admissible $u$ fail for that coefficient. The [determinant sieve](research/InverseSum.md) rules out uniform lower bounds for ordered short hits at very small $du$ among all primes on paper. The simultaneous failure of all Type II rows remains largely unused.

## Ranked next assignments

| Rank | Goal | First test and stopping rule |
|---|---|---|
| 1 | Cover opposite roots using different moduli. | For $\ell\mid p^2+44$, solve $4h_i=m_i\ell+1$, $r_i\mid h_i^2$, $m_i\mid p+4r_i$ separately with opposite residues at $\ell$. Prove $\gcd(h_1,h_2)\mid m_1-m_2$ in integers. Use the same $p$ at both cofactors. Test the 341 failures through offset 23, then require an unbounded family or a finiteness proof. One orientation suffices if another argument forces it. |
| 2 | Resolve the exceptional identity in [RootLimit](research/reviews/RootLimit.md). | Start at $m=7$, $p\equiv4\bmod7$. Prove the reduction to $m\ell=88HAB-1$, $\ell\mid A^2+11B^2$, $m\mid A^2-11B^2$ and determine the sign using $p$. Seek a strict descent or an infinite parametrization. A finite scan at 7 leaves this case open. |
| 3 | Couple three factorizations at 11. | Prove the [gcd formula](research/reviews/ElevenBranch.md) for $K=(11p+1)/4$ and $R=(p^2+44)/15$. At shared 71 only two lists survive and a residue 4 divisor of $K$ is automatic. Combine exclusion of primes of $K$ in classes 2 and 6 with all offset failures. Test the unbounded pure 23 family separately. Require a family removed or a new joint condition. |
| 4 | Vary the coefficient in both classes modulo 5. | For $du^2=11+15j$ apply [NormSwitch.fifteen](ESC/NormSwitch.lean) to allocations $1,3$. Preserve the Jacobi sign and $4du<p$. Test 38523601 and the twelve misses retaining 15. Then replace 11 by a negative coefficient available when $p\equiv4\bmod5$, where negative 11 is impossible. Require a choice forced at one arbitrary input. |
| 5 | Derive a parity change at a shared factor. | Prove the [gcd partition](research/reviews/AllParity.md) for an odd modulus. Track the overlap of the two supports and the unit filter when a prime is added. Test 17929 and 3049 where unfiltered parity fails in opposite directions. Retire if computing the change requires finding the target first. |
| 6 | Revisit the [affine tests](research/SharedHe.md) only with new factor information. | Formalize the bound for a fully shared divisor. For partial sharing write $q=\ell z=ke-1$ at a common factor $\ell>5$. Test the two congruences at $\ell,z$ after excluding the offset-11 pattern. All 49 successes in the [pilot](research/reviews/SharedHe.md) already use 3 or 5. Require a new implication beyond those automatic factors. |

Refresh primary papers, GitHub, AI proof archives and notebooks against [the scan log](research/Literature.md) before assigning tasks. Reassess whether each implication could force existence. Seek separate adversarial review and run kernel checks before integration. Reopen the Auro Zera trail only on a change to the missing witness or the finite search.

## Current round outcomes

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
