# Instructions for agents

These rules bind every agent that works in this repository, including Codex and Claude. Use the [current queue](WORKQUEUE.md) and [resume notes](STATE.md#resume). Historical assignments in the [archive](archive/2027-01-01/README.md) are inactive.

## Read first

1. [PROGRAM.md](PROGRAM.md): the obstacle (D), the three facts, the gate and the programs.
2. The notebook of the program you will work on: [A](programs/A.md), [B](programs/B.md) or [C](programs/C.md).
3. [research/DeadEnds.md](research/DeadEnds.md). Do not reopen a family listed there without a proposal of type G, B or X that names what is new.

For a proof of existence, start with [complete Type II failure](research/Remaining.md) and [the current milestone](programs/C.md#the-next-proof-obligation). Distinguish the consequences of failure at every index from the checks at individual offsets. Record what new class or proof obligation the proposal would settle.

## Before you start

Write the **gate sentence**: *if this succeeds, what is still left to prove at an arbitrary residual prime?* Classify it with the table in [PROGRAM](PROGRAM.md#the-gate).

* Types D, S, R, F, M, A (outside program B) and U are rejected. Add one line to DeadEnds if the family is new, and stop. Do not write a research note for it.
* Types G, B, X and P proceed. Pick one open milestone from the matching notebook and write its expected outcome and kill criterion in the notebook before doing the work.

A proposal that ends in "it remains to show that some divisor of $N$ lies in the class $c$ modulo $m$", for any $N$, $c$, $m$, is type D however new the coordinates are. A proposal that controls only which primes are quadratic residues, which primes are negative or which norm forms represent something is type S.

## During a round

* Work on one milestone. Keep Lean proofs, paper arguments and computations labeled separately.
* Test any claimed mechanism at the hard primes in [HardPrimes](research/HardPrimes.md) (8803369, 1001547692209, 100001296903369) and the program B suite, not at primes with early Type II hits.
* Do not open a new file in `research/` unless the milestone calls for it. Put results in the program notebook.
* Do not add equivalences of the form `conjecture_iff` unless a milestone asks for one.
* Use computation only to suggest a statement to prove or to kill a lemma or milestone ([Computation](PROGRAM.md#computation)). Finite checks are never progress by themselves.

## After a round

1. Ask a different agent to refute the result. Record the review in `research/reviews/`.
2. Append a log entry to the notebook: date, milestone, gate sentence and type, outcome (completed, failed with reason, or killed), reviewer.
3. Update DeadEnds if anything died, then the [queue](WORKQUEUE.md) and [state](STATE.md).
4. Run `scripts/check.sh` and fix any failure before pushing.
5. Every fifth round of a program, write a retrospective in its notebook and decide whether it continues.

Progress is measured only by milestones completed or killed, theorems of types G, B or X, and program A deliverables. The number of declarations, notes, equivalences or finite checks is not progress.

## Build

```bash
lake exe cache get
```

```bash
scripts/check.sh
```

Use `scripts/check.sh --replay` after changes to central Lean results. The toolchain is Lean 4.36.0 with the pinned Mathlib. Python scripts need Python 3.10 or later; [hard_primes.py](scripts/hard_primes.py) also needs SymPy and NumPy.
