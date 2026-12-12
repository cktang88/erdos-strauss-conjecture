# Project state

December 11, 2026, Chicago. **The full conjecture remains open in this project.** The working branch is [main](https://github.com/cktang88/erdos-strauss-conjecture). See [the ranked queue](WORKQUEUE.md) and [literature](research/Literature.md).

## Checked and integrated

* [Statement](ESC/Statement.lean) connects the rational question to positive integer arithmetic and proves reduction to prime inputs.
* [Equivalence](ESC/Equivalence.lean) and [Distinct](ESC/Distinct.lean) prove that the two global formulations are equivalent. The strict threshold matters at 2. [Independent internal review](research/reviews/Distinct.md) checked the statement and the distinctness proof.
* The Lean toolchain and Mathlib version are pinned. No external proof repository is required.

## Current work

The early residue filter and two bounded witness searches are integrated. Cross-shift and character results are in review. The next proof obligation is existence of a witness for **every** prime that survives the filters. Neither an average estimate nor success at a large finite cutoff gives that implication.

## Resuming

Start from the newest main, preserving local edits. Compare the queue with recent commits and the linked primary sources. Claim a concrete test that could remove or narrow a proof obligation. Update the queue with the exact statement, outcome, scope and separate reviewer. Run the Lean build and axiom checks before pushing the reviewed result. Keep the conjecture marked open until there is a proof of the full target or a certified counterexample.

## Exact test for disproof

[Search.lean](ESC/Search.lean) proves that a prime congruent to 1 modulo 4 with `primeSearch p = false` is necessary and sufficient for a disproof. [Completion.lean](ESC/Completion.lean) proves the test complete at every such prime. Its three scans examine at most $3k(\lfloor\log_2 k\rfloor+2)$ slots for $p=4k+1$. [Independent tests](research/reviews/Completion.md) cover all 1,503 admissible prescribed denominators for those primes below 200. The test terminates for an individual prime. There are infinitely many primes to consider.

## Reviewed branches

* [Mordell](ESC/Mordell.lean) proves the exact filter `ThirdResidual` for failure of all positive offsets through 12. This includes the three possible offsets 3, 7 and 11 on hard primes.
* [TypeII](ESC/TypeII.lean) supplies a complete two-branch sieve and a second finite search. [SieveDepth](ESC/SieveDepth.lean) proves two fixed cutoffs can fail together at arbitrarily large solvable primes.
* [Claims](ESC/Claims.lean) rules out fixed search rectangles. The [source audit](research/reviews/Claims.md) independently reproduces an actual miss at $165199609=12853^2$ and confirms the unresolved assumption in the linked proof. The proposed algorithm fails. The equation has a solution there.
