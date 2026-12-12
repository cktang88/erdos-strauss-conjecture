# Ranked work queue

Updated December 11, 2026, 11:29 p.m. Chicago. [State](STATE.md) · [Exact inverse test](research/Inverse.md) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## Strategy assessment

**At entry**, we needed a reason a prime missing the complete Type II test must have a Type I witness. We tested a specific proposed covering by exact divisors and both signed remainders. **At exit**, [four explicit misses](research/Blind.md) eliminate that proposal. The [complete inverse criterion](ESC/InverseMordell.lean) offers a test that survives this objection. It is still possible, as far as the argument goes, for all rows to miss at one prime. No sharper exceptional-set bound or universal existence result is claimed.

Adding more special cases after each miss is yielding little. Changing a modulus while retaining its two residues can fail on an [infinite progression](research/JacobiRows.md). A [successful descent](research/Index.md) assumes an initial hit. Record both limits and redirect the main effort to contradictions from **simultaneous failure**. Treat a positive lower bound for the number of hits at one arbitrary prime, a new cross-index restriction with a testable consequence, or an independently certified exhaustive miss as progress on that gap. Keep improving a decision procedure only when it enables such a test.

## Next six assignments

| Rank | Question and first test | What would change the decision |
|---|---|---|
| 1 | Under failure of both branches, every $0<u<p$ forbids divisors of $p+u$ congruent to either $-p$ or $-1$ modulo $4u$. The first is the [unit quotient](ESC/One.lean), the second is [Type II](ESC/Remaining.lean). [Paired residues](research/Cofactor.md) require the extra factor $2^{v_2(p+u)}$ for odd $u$. For $p+u=qC$, test a proper factor $c$ of $C+j$ joined to $q$ at $U=u+jq<p$. | Using $q$ or its entire cofactor already repeats an existing search. For $1<c<C+j$ compare factors of $4kp+1$ and $4g+1$ at $q\mid M$. For $q\nmid M$ a common factor $q$ requires $k\ne g$. Seek an actual target residue, beyond divisibility by $q$. Test the six classes, especially the distinct outcomes at 131041 and 241921. Avoid replacing a forbidden product by a forbidden prime. |
| 2 | For $t\equiv3\bmod4$, $K=(pt+1)/4$, failure forbids opposite divisors of $K$ modulo $t$. Couple this to the dual test through $K$ and $p+t$ as $t$ varies. Start with the forbidden class $-1$ in the [third unit row](research/One.md) and its complement. | Require a lower bound on **distinct** target residues, or a relation between two different $t$. [Collision counts](research/Collision.md) conditional on a successful window cannot initiate the argument. Test $p=944329$, $t=155,179$. |
| 3 | Can the least nonresidue $d$ **together with** the [supplied primes](research/GlobalII.md) force a [ratio](research/Ratio.md)? Try to defeat the union using the exact valuation obstruction $v_q(x)=1$ and $q\mid\gcd(y,w)$. Start with $3361$ and $12721$. | All 20,513 primes in the six classes below $10^7$ passed the union in Python. A single exhaustive miss retires this restriction. A proof needs to explain how to find $x$ without a starting completion. |
| 4 | Use the full [inverse test](research/Inverse.md) to examine a proposed zero count. For each miss examine $c\nmid gu^2$ at $u=(r+p)/(4g)$, then use $d\equiv-4g^2\bmod z$ for the lifts. Seek a forced **change of residues** from a missed pair. | Reject an inference using only signs at fixed $r,t$ against $p\equiv7561\bmod600600$. At 1564921 and 6441481 a different direct hit must change both ordered coordinates of the specified witness. A descent starting at a lift cannot exclude zero hits. |
| 5 | Try a different pointwise count for $p=urt-u-r$ via $(ut-1)(rt-1)=pt+1$. Equivalently $p$ is the determinant of the tridiagonal matrix with diagonal $u,t,r$ and adjacent entries 1. Check fixed-length continued-fraction literature for a result preserving $r,t\equiv3\bmod4$ and this **exact** numerator. | Keep the method only if it controls a fixed $p$. A density result, or existence of an expansion with unrestricted length, does not suffice. The [Dickson obstruction](research/One.md) concerns bounded coordinates, not this unrestricted family. |
| 6 | Independently audit any changed external proof and attack the proposed strongest implication above with explicit adversarial inputs. Evaluate whether [Dahan](https://arxiv.org/abs/2611.08717) or [Trybushnyi](https://arxiv.org/abs/2611.14167v2) can exploit *joint* exclusion to go beyond their counting statements. | Reopen a closed claim only on an actual change to the relevant proof or hypotheses. An exceptional-set bound tending to infinity permits a single exception. For a candidate disproof rerun both branches and an independent sorted-denominator enumeration before attempting a kernel certificate. |

The first two questions must use genuine constraints at more than one index. Run the ratio and analytic routes in parallel so a negative outcome does not lead straight back to another search cutoff. Check the latest primary sources for each assignment, then assign a different reviewer after completion.

## Results of this round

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
