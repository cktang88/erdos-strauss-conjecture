# December 13, Chicago · review of six proposed routes

All six authors first checked current sources and worked separately. Each completed result then went to another agent. Mathematical arguments here are on paper unless the linked Lean file proves the statement.

| Proposal | Independent check | Decision |
| --- | --- | --- |
| [Change both signs](../Shear.md) | The small-length reviewer recovered both progressions and 1,120 exact hits on 670 starts, and checked the progression of primes. | Use the signed difference only. Any iteration with fixed $e$ can be trapped. |
| [Minimize length](../LengthMiss.md) | The shear reviewer recompiled the scan and compared it with direct factorization. Both minima, the counts and all three minimizers at the larger input agree. | Retire the universal claim for $L\le5$. Both inputs have Type II solutions. |
| [Exchange a factor](../FormExchange.md) | The automata reviewer rederived the bounds, replayed the reduced forms and found three examples where the larger diagonal exceeds the seed search bound. | Distinguish the two orientations in that experiment from the bounded theorem. |
| [Select a lattice](../MarkedLattice.md) | The directed-stage reviewer checked local isometry and independently recovered 12 and 26 candidate rows. | Local equivalence does not decide the global basis condition. |
| [Shorten a stage](../Directed.md#the-first-negative-prime-and-the-two-possible-changes) | The lattice reviewer independently recovered 9 and 48 triples and checked the character signs. | Only the cap of two negative occurrences has been refuted. |
| [Classify rows on primes](../PrimeAutomata.md) | The exchange reviewer checked the actual hypotheses of FHRSS Proposition 3.8 and Adamczewski–Drmota–Müllner Theorem 1.4 and the density transfer. | Limit the conclusion to the exact decisions studied. Choosing some solution remains possible. |

The parent recompiled the C++17 scan with assertions, ran the four Python replays and incorporated the corrections above. The longer C++ scan runs separately from the Lean check.
