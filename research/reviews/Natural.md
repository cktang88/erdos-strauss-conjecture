# Review of six attempts at a direct construction

December 13 evening, Chicago. Each investigator first refreshed the relevant primary literature, Lean projects and notebook searches. Each argument was assigned to a different investigator for adversarial checking. The source links are in the notes.

| Attempt | Independent reviewer | Result and scope |
|---|---|---|
| [Three-coordinate change](../Thirds.md) | Quadratic forms | Checked Pasky's reported pool size, the reduced ratio, the congruence and both exact changes at 322030801. The first search used knowledge of both endpoints. The later one-sided search recovers that certificate from $3/p$ data and also a different solution. |
| [Three Gaussian matrices](../GaussianPaths.md) | Three-coordinate change | Verified the parity choices, sign changes, determinant and inverse construction. At 2521 all 103 candidates fail individually and six pairs pass. The early three-offset filter was used for the larger sample only. |
| [Vieta orbits](../VietaOrbits.md) | Orthogonal frames | Verified termination and the valuation decoder, including the distinction between a balanced seed with integral valuations at $p$ and one with integral coordinates. Independently recovered the triples at eight primes. The checked sample starts from known solutions. |
| [Orthogonal frames](../Orthogonal.md) | Vieta orbits | Checked the saturated lattice quotient, Mordell's binary form theorem via Hoffmann, dimension obstruction, both examples at 2521 and the loss under projection. The real motion can leave the integer lattice. |
| [Cancelling pair](../Rectangle.md) | Positive splitting | Verified both disjoint replacements, the reduced denominator of $Q$, the merge and the six hub exclusions by exact arithmetic. Rational $Q$ is available after a solution is supplied. Integral $Q$ is extra. |
| [Positive splitting](../Refinement.md) | Cancelling pair | Recomputed all five steps at 1201 and the final merge. Confirmed the common refinement and binary expansion arguments. Connectivity requires no bound on the number of simultaneous terms. The construction of a connecting path takes both lists as input. |

The three-coordinate investigator independently checked the follow-up [Lean transfer](../../ESC/RatioTransfer.lean), [script](../../scripts/thirds.py) and the reduced progression in the Dirichlet corollary. The Gaussian investigator rechecked the [matrix proof](../../ESC/GaussianPaths.lean) and repeated the [matched-size test](../../scripts/gaussian_paths.py). Both intervals and paths covered the entire sample. That comparison controls set size alone. The [rewrite proof](../../ESC/Refinement.lean) uses a single family of adjacent splits. The binary estimate is separate.

**Verdict.** Keep the constructive transfer, the exact matrix and rewrite statements, and the paper classifications with their hypotheses. No tested family selects a successful input universally. The next step must produce compatible data forward from a given prime. The general proof cannot rely on the success of a small prescribed set of offsets or on reversing a known output.

A final independent enumeration by the Gaussian investigator used row norms to generate all nonnegative starting matrices at 3361. This confirmed 36 inputs, 1,935 after decreasing moves, 137 eligible offsets counted with their matrices, 18 passing the first divisibility and zero full certificates. The main [enumeration](../../scripts/matrix_transfer.py) instead reconstructs $q,t$ from their product and sum of squares. Both allow unreduced input ratios.
