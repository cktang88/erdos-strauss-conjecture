# Long-term program

**Current priority, January 1 UTC.** Prove the [remaining implication](research/Remaining.md) for a single prime under simultaneous failure of both Type II tests throughout their allowed range. [Program C](programs/C.md#the-next-proof-obligation) leads. [Program B](programs/B.md) checks proposed mechanisms. [Program A](programs/A.md) is parked.

[Work queue](WORKQUEUE.md) · [Agent protocol](AGENTS.md) · [Dead ends](research/DeadEnds.md) · [State](STATE.md) · [Previous program](archive/2027-01-01/PROGRAM.md)

## The obstacle, stated once

Every approach in this repository reaches a statement of this shape.

> **(D)** For the given $p$ there are parameters, drawn from a finite set fixed by $p$, such that some divisor of an integer $N$ lies in one prescribed residue class modulo $m$, where $N$, the class and $m$ are determined by $p$ and the parameters.

Examples are the second QuickII test (a divisor of $x^2$ in the class $-x$ modulo $4i-1$), Type I ($s\mid4a^2d+1$ with $s\equiv-p\bmod4ad$), [RemainderPair](research/RemainderPair.md), [LongRemainder](research/LongRemainder.md) and all 36 theorems of the form `conjecture_iff` in [ESC](ESC). Three facts show that (D) is the problem itself, not an artifact of the method.

1. **The last step is a divisor condition.** For coprime $a,b$, $a/b=1/y+1/z$ if and only if $(ay-b)(az-b)=b^2$, that is, $b^2$ has a divisor congruent to $-b$ modulo $a$. Any three-term solution ends with such a two-term step.
2. **The search space is finite and polynomial.** With $x\le y\le z$, $x\le3p/4$, $y\le2px\le3p^2/2$ and $z\le pxy\le9p^4/8$. Units, Pell solutions and other objects of exponential size cannot produce a solution directly.
3. **The expected number of solutions is only polylogarithmic.** By [Elsholtz–Tao](https://arxiv.org/abs/1107.1010), $\sum_{p\le N}f(p)\asymp N\log^2N$ up to a $\log\log N$ factor, so a prime has about $(\log p)^3$ solutions on average. Estimates for an individual $p$ lose a power of $p$. Counting and sieve arguments therefore give "almost all" theorems and cannot give every prime. The literature bounds of the form $N\exp(-c(\log N)^{\theta})$ are examples.

The quadratic part of (D) is understood. By [HardPrimes](research/HardPrimes.md), reciprocity turns the quadratic character of the relevant divisors modulo $q$ into the character modulo $p$, and Burgess's bound controls that on long ranges. What remains is the exact class, with no known reciprocity and only a polylogarithmic count.

**The sharpest form.** In the [forms picture](programs/C.md#december-14-2026--c3-set-up), one family of Type II hits comes from representations $p=xy+yz+zx$ with $z$ even and $x\equiv z-1\pmod{2z}$, that is, binary forms with $AC-B^2=p$ plus one congruence. Reduction theory controls inequalities, and genus theory controls congruences with a fixed modulus. (D) is a congruence whose **modulus depends on the solution itself**, and no known tool controls that.

**Status.** No known route leads to a full proof. The immediate goal is to exploit complete failure across indices. A proof for a specified subclass must identify the remaining inputs.

## The gate

Before any work starts, the proposer writes **one sentence: what is left to prove at an arbitrary residual prime if the proposal succeeds?** A reviewer classifies the answer. The proposal is rejected if the answer is of type D, S, R, F, M, A or U. It is accepted only if it is of type G, B, X or P.

| Type | Meaning | Decision |
|---|---|---|
| **D** | Statement (D) in new coordinates | Reject |
| **S** | Only quadratic characters, negative primes, norm-form representations or Jacobi signs | Reject (already controlled) |
| **R** | A finite menu of rules, formulas or residue classes | Reject (Mordell's obstruction; [QuadraticMenus](research/QuadraticMenus.md)) |
| **F** | Checks or counterexamples at primes with Type II hits by index 10 | Reject unless the primes come from the hard-prime suite |
| **M** | Moves, shears or descents that preserve the pool of divisors | Reject ([Shear](research/Shear.md) invariant) |
| **A** | Counting, sieves or averages | Reject as a route to every prime; allowed only for program B |
| **U** | Objects of exponential size, such as units | Reject (fact 2) |
| **G** | A **guarantee**: a proof that a divisor lands in the exact class, for every prime of an infinite set not defined by finitely many residue classes, together with a plan to enlarge the set | Accept into program C |
| **B** | A **barrier**: a theorem that a stated kind of information cannot force a solution | Accept into program B |
| **X** | An **exact identity** expressing a count of solutions through a quantity proved positive by an identity rather than an estimate | Accept into program C |
| **P** | A deliverable on the [publication list](README.md#publication-candidates-december-2026) | Accept into program A |

Proposals of types D through U are recorded in [DeadEnds](research/DeadEnds.md) with one line and are not worked on.

## Programs

The [work queue](WORKQUEUE.md) sets the order. Keep one log per program. A round must move a milestone or meet a stated stopping condition.

### A. Deliver what is already done

**Parked.** The [publication notebook](programs/A.md) retains the literature check, intermediate length bound and formalization report. These are independent deliverables. The [publication list](README.md#publication-candidates-december-2026) describes the original scope.

### B. Map the barrier

Use [the controls](programs/B.md) to challenge a specific proposed implication. An index with the right signs can still lack the exact target. A prime with a late Type II solution can test deductions from a short failed prefix. It cannot test the hypothesis of complete failure. Treat [B2](programs/B.md#december-14-2026--b2-first-milestone) as finite evidence and [B4](programs/B.md#december-31-2026--b4-bounded-character-orders-in-a-quickii-row) as a restriction on the stated class of tests.

### C. Search for a guarantee

[Current milestone](programs/C.md#the-next-proof-obligation) · [Fourier assessment](programs/C.md#what-the-fourier-tests-settle)

Seek a guaranteed hit or a positive identity (G or X) at a fixed input. Derive a constraint from complete Type II failure and use it to force a Type I hit or preclude joint failure. Name where the failures enter and what input class, if any, remains. A direct theorem guaranteeing a solution for every residual prime also closes this step.

C1 identities and C3 inequalities remain possible tools. C2's original primality search was retired after B2. The Fourier examples and arithmetic supply proofs are retained for their precise conclusions. Sign counts by themselves leave the fixed input untreated.

## Round protocol

1. Choose a milestone from a program. Write the gate sentence and its type.
2. State the expected outcome and the kill criterion before starting.
3. Do the work. Lean proofs, paper arguments and computations stay labeled separately.
4. Have a different agent try to refute it.
5. Update the program notebook, [DeadEnds](research/DeadEnds.md) if anything died, and the queue. Do not open a new research note unless the milestone asks for one.
6. Every fifth round, write a retrospective in the notebook: which milestones moved, which were killed, and whether the program should continue.

## Computation

A finite check proves nothing about all primes; the conjecture has been verified by computer far beyond any range used here without being settled. Computation has two legitimate jobs only:

1. suggest the exact statement to prove, as tables suggested the classical formulas for sums of squares;
2. kill a false lemma or a milestone before anyone spends time proving it.

A round that consists only of computation counts only if it kills a milestone or a candidate lemma. Results that rest on finite data are labeled as such, and a direction killed on finite data is a judgment, not a theorem.

## Measures of progress

For the universal conjecture report the exact input class eliminated, the missing implication weakened or the proposed implication refuted. A finite counterexample can retire a lemma. Another equivalent test, a larger census, an improved constant or an average alone leaves the universal step open.

Record publication deliverables (P), barriers (B) and guarantees or identities (G, X) with their actual scope. Keep Lean checks, paper arguments and finite controls separate.
