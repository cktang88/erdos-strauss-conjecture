# Review of six quotient investigations

December 13, 2026, Chicago. Each investigator started with a fresh search and then reviewed a different completed argument. Primary links and hypotheses are in the individual notes. [Exact integer checks](../../scripts/quotient_checks.py) run with the standard check script.

| Investigation | Independent reviewer | Verdict and limit |
|---|---|---|
| [Marked products and quotients](../TwoReturns.md) | Prime selection | The walk count handles repeated vertices and charges each possible interior position separately. At 115 the two sets have identical counts on each orbit and zero product matrices at every power, with different quotient counts. The inequalities are sufficient tests. |
| [Long offset and sign](../LongRemainder.md) | Geometry | The threshold gives $H\le t$ and coprimality rules out equality. The gcd recovers the primitive ratio, with the sign deciding admissible multiples. The choice of a negative offset and the choice of the long offset are separate. |
| [Nested divisors](../NestedDivisors.md) | Local congruences | Verified the reduced progression, the division into two size ranges and both controls. The two divisibility exclusions apply at every positive offset containing the indicated input. The signed interpretation uses the negative-row hypotheses. Other inputs remain available. |
| [Proper split](../ProperSplit.md) | Distribution | Checked the counting argument, simultaneous local conditions and nonconstant residual factors. The proper split is unconditional on the specified progression. The simultaneous exclusions use Schinzel H for the quadratic factors and Dickson suffices for the linear cases described there. |
| [Two primitive representations](../TwoRepresentations.md) | Rational descent | Checked the common rescaling by 28, the variable-ratio argument, exceptional specializations and the use of Fuchs et al. The count only concerns a finite menu of rational rules at the same shift. It does not force full QuickII failure. |
| [Rational descent](../RationalScale.md) | Quadratic forms | Rechecked the factor of four separately for odd and even $ab$, the exceptional primes dividing the ratio and all 61 triples at 39769. All 116 mixed ratios fail the specified descent. This leaves other ways to combine smaller primes open. |

The prime-selection reviewer also checked both Lean modules [LongRemainder](../../ESC/LongRemainder.lean) and [TwoReturns](../../ESC/TwoReturns.lean), including the example with positive quadratic sign at $p=1201$ and the two counts at 69001 and 82009. The project audit and both kernel replays passed. The sign and multiplicity analysis, general walk count, arithmetic selection tests and four remaining investigations are on paper. No outside proof, GRH, Dickson or Schinzel assumption enters either Lean module.

**Decision.** Seek a choice of offset from the arithmetic of the input prime. No calculation in these six investigations yet produces one under the outstanding hypotheses. A witness at a control prime with Type II elsewhere tests a local implication only.
## Follow-up on consecutive pairs

The geometry reviewer checked the [descent](../Neighbor.md), including the parity correction. A tentative enumeration of the final quadratic had missed a root, and an apparent exception had even sum and odd difference, which is impossible for integer denominators. [Neighbor.separate](../../ESC/Neighbor.lean) avoids enumeration entirely by proving $4nk\le4+c$ and using the original parity and congruence equations. In particular the proof keeps $H\equiv G\equiv N\bmod2$ when lifting from the quadratic to integers. It rules out two adjacent integral ratios at the same sum for $p\equiv1\bmod8$. It makes no claim that a first integral ratio occurs.
