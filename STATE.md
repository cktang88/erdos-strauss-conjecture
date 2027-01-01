# Project state

January 1, 2027 UTC · **Open.** [Work queue](WORKQUEUE.md) · [Program](PROGRAM.md) · [Proof map](README.md#proof-map) · [Reviews](research/reviews)

## Current result

The [remaining implication](research/Remaining.md) is equivalent to Erdős–Straus. For a residual prime $p=4M+1$ with both Type II tests failing throughout $1\le i\le\lfloor\sqrt{M/3}\rfloor$, obtain a Type I triple. The [next milestone](programs/C.md#the-next-proof-obligation) is a deduction from simultaneous failure for the same input.

| Evidence | What is still missing |
|---|---|
| [Sign propagation](programs/C.md#january-1-2027-utc--c3-positivity-of-an-odd-packet) certifies selected exact targets. | [All three examples](programs/C.md#direct-checks-on-the-four-reported-rows) have Type II hits elsewhere or at the selected index. Four sign samples versus at least 368 compares two Fourier rules. That norm has only 32 divisors. |
| [Many gcds](programs/C.md#january-1-2027-utc--c3-sparse-signed-certificates-at-many-gcds) and [short ordered lists](programs/C.md#combining-the-odd-packet-and-the-arithmetic-count) hold for almost all inputs in the specified progressions. | The proofs count actual hits before recovering signs. They permit exceptional primes, including possible inputs with complete Type II failure. |
| [B4](programs/B.md#december-31-2026--b4-bounded-character-orders-in-a-quickii-row) limits tests using bounded character orders at one index. | A criterion for an exact hit must distinguish the false positives or use additional information. |

The [review of C3](programs/C.md#what-the-fourier-tests-settle) explains why optimizing the certificate alone is parked. A new formulation counts toward a proof only when it removes a specific obstacle. The [older record](archive/2027-01-01/STATE.md) contains the detailed Lean map, historical scans, computations and earlier proposals.

## Verification record

With Lean 4.36.0 and pinned Mathlib, [the check script](scripts/check.sh) built the library and [Audit.lean](Audit.lean) audited 4,079 theorem declarations across 176 modules. The separate kernel and Nanoda replay at [5372158](https://github.com/cktang88/erdos-strauss-conjecture/commit/5372158ebf4ea842839a37955c89f2df882e4534) covered 78,771 exported declarations including dependencies. The [finite sign lemmas](ESC/NormSigns.lean) assume the indicated inversion identities and bounds. The [arithmetic supply argument](research/reviews/NormAbundance.md) is a paper proof. The reviews are internal.

## Resume

Read [AGENTS.md](AGENTS.md), the [gate](PROGRAM.md#the-gate), the [current queue](WORKQUEUE.md), the relevant program notebook and [DeadEnds](research/DeadEnds.md). Older resume instructions and dated recommendations in research notes are historical. No scheduled search is part of this plan.
