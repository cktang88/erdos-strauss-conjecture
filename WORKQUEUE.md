# Ranked work queue

January 1, 2027 UTC · [State](STATE.md) · [Program](PROGRAM.md) · [Agent protocol](AGENTS.md) · [Past decisions](archive/2027-01-01/WORKQUEUE.md)

## First priority · Complete Type II failure

For one residual prime $p=4M+1$ suppose that **both** [Type II tests](research/Remaining.md) fail for **every** $i$ with $1\le i$ and $3i^2\le M$. What forces a Type I solution for this same prime? [Program C](programs/C.md#the-next-proof-obligation) owns the question. The implication remains open.

- [ ] **Find a consequence of joint failure.** Identify an obstruction that can hold at a single index but cannot persist across the required range, or a constraint linking different indices. Give the deduction from the actual failed tests. State the exact indices used.
- [ ] **Use that constraint.** Rule out simultaneous failure on a defined subclass, or force a Type I witness there. Verify the exact congruence, positivity and decoded denominators. Give a mathematical description of the inputs still uncontrolled. A pointwise proof for every residual prime would also suffice.
- [ ] **Try to refute the proposed implication.** Check the [hard primes](research/HardPrimes.md), [Program B controls](programs/B.md) and existing [dead ends](research/DeadEnds.md). Separate delayed success from complete failure. Record an independent review of any claimed result under the [protocol](AGENTS.md).

**Stop a proposal** if it only rephrases the unknown divisor, needs a prior hit to certify a hit, or leaves all exceptional inputs untouched. Require the [gate](PROGRAM.md#the-gate) before a new round. A smaller sign budget, more examples, a better constant or a smaller exceptional set counts toward the universal implication only when it removes a named obstacle.

## Evidence and parked work

- [x] [Compare the four Fourier examples with direct search](programs/C.md#direct-checks-on-the-four-reported-rows). All three primes already pass Type II. The comparison measures signs for two inequalities. No search speedup was established.
- [x] [Locate the source of existence](programs/C.md#where-existence-enters-the-proof). In the abundance proofs the arithmetic count supplies the hits before sign reconstruction.
- **Program B** supports a proposed lemma by testing exactly what its hypotheses distinguish. General benchmark expansion and additional unconditional averages are parked.
- **Program A** keeps the [publication tasks](programs/A.md) available. They are separate from the existence problem.
- Earlier sign optimization, fixed-row transfer, source scans and alternative parametrizations are in the [archive](archive/2027-01-01/README.md). Their proposed next steps are historical. Revisit a method when it supplies a new implication under the gate.
