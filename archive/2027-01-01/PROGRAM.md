> Historical snapshot of [PROGRAM.md](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/PROGRAM.md). Instructions and priorities here are inactive. [Archive index](README.md).

# Long-term program

Adopted December 14, 2026. [Agent protocol](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/AGENTS.md) · [Dead ends](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/DeadEnds.md) · [Queue](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/WORKQUEUE.md) · [State](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/STATE.md)

The rounds of December 11–13 produced many correct statements and almost no movement on the open step. Each round rewrote the same divisibility condition in new coordinates. This file replaces open-ended rounds with a fixed statement of the obstacle, a gate that every proposal must pass first, and a few long-running programs with milestones and kill criteria.

## The obstacle, stated once

Every approach in this repository reaches a statement of this shape.

> **(D)** For the given $p$ there are parameters, drawn from a finite set fixed by $p$, such that some divisor of an integer $N$ lies in one prescribed residue class modulo $m$, where $N$, the class and $m$ are determined by $p$ and the parameters.

Examples are the second QuickII test (a divisor of $x^2$ in the class $-x$ modulo $4i-1$), Type I ($s\mid4a^2d+1$ with $s\equiv-p\bmod4ad$), [RemainderPair](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/RemainderPair.md), [LongRemainder](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/LongRemainder.md) and all 36 theorems of the form `conjecture_iff` in [ESC](https://github.com/cktang88/erdos-strauss-conjecture/tree/5372158ebf4ea842839a37955c89f2df882e4534/ESC). Three facts show that (D) is the problem itself, not an artifact of the method.

1. **The last step is a divisor condition.** For coprime $a,b$, $a/b=1/y+1/z$ if and only if $(ay-b)(az-b)=b^2$, that is, $b^2$ has a divisor congruent to $-b$ modulo $a$. Any three-term solution ends with such a two-term step.
2. **The search space is finite and polynomial.** With $x\le y\le z$, $x\le3p/4$, $y\le2px\le3p^2/2$ and $z\le pxy\le9p^4/8$. Units, Pell solutions and other objects of exponential size cannot produce a solution directly.
3. **The expected number of solutions is only polylogarithmic.** By [Elsholtz–Tao](https://arxiv.org/abs/1107.1010), $\sum_{p\le N}f(p)\asymp N\log^2N$ up to a $\log\log N$ factor, so a prime has about $(\log p)^3$ solutions on average. Estimates for an individual $p$ lose a power of $p$. Counting and sieve arguments therefore give "almost all" theorems and cannot give every prime. The literature bounds of the form $N\exp(-c(\log N)^{\theta})$ are examples.

The quadratic part of (D) is understood. By [HardPrimes](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/HardPrimes.md), reciprocity turns the quadratic character of the relevant divisors modulo $q$ into the character modulo $p$, and Burgess's bound controls that on long ranges. What remains is the exact class, with no known reciprocity and only a polylogarithmic count.

**The sharpest form.** In the [forms picture](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/programs/C.md#december-14-2026--c3-set-up), one family of Type II hits comes from representations $p=xy+yz+zx$ with $z$ even and $x\equiv z-1\pmod{2z}$, that is, binary forms with $AC-B^2=p$ plus one congruence. Reduction theory controls inequalities, and genus theory controls congruences with a fixed modulus. (D) is a congruence whose **modulus depends on the solution itself**, and no known tool controls that.

**Status.** No known route leads to a full proof. The programs aim at what can be proved: barrier theorems (B), infinite families and formal proofs (A, C), and one long shot, a correspondence that removes the moving modulus (C3).

## The gate

Before any work starts, the proposer writes **one sentence: what is left to prove at an arbitrary residual prime if the proposal succeeds?** A reviewer classifies the answer. The proposal is rejected if the answer is of type D, S, R, F, M, A or U. It is accepted only if it is of type G, B, X or P.

| Type | Meaning | Decision |
|---|---|---|
| **D** | Statement (D) in new coordinates | Reject |
| **S** | Only quadratic characters, negative primes, norm-form representations or Jacobi signs | Reject (already controlled) |
| **R** | A finite menu of rules, formulas or residue classes | Reject (Mordell's obstruction; [QuadraticMenus](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/QuadraticMenus.md)) |
| **F** | Checks or counterexamples at primes with Type II hits by index 10 | Reject unless the primes come from the hard-prime suite |
| **M** | Moves, shears or descents that preserve the pool of divisors | Reject ([Shear](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/Shear.md) invariant) |
| **A** | Counting, sieves or averages | Reject as a route to every prime; allowed only for program B |
| **U** | Objects of exponential size, such as units | Reject (fact 2) |
| **G** | A **guarantee**: a proof that a divisor lands in the exact class, for every prime of an infinite set not defined by finitely many residue classes, together with a plan to enlarge the set | Accept into program C |
| **B** | A **barrier**: a theorem that a stated kind of information cannot force a solution | Accept into program B |
| **X** | An **exact identity** expressing a count of solutions through a quantity proved positive by an identity rather than an estimate | Accept into program C |
| **P** | A deliverable on the [publication list](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/README.md#publication-candidates-december-2026) | Accept into program A |

Proposals of types D through U are recorded in [DeadEnds](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/DeadEnds.md) with one line and are not worked on.

## Programs

Each program keeps one notebook file and advances by milestones. A round must either complete a milestone, record a failed milestone with its reason, or trigger a kill criterion. A round that only adds new notes does not count.

### A. Deliver what is already done

Notebook: [programs/A.md](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/programs/A.md).

1. Literature check for the [rewrite completeness theorem](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/ESC/Refinement.lean). Decide whether it is folklore.
2. Formalize the paper bound on intermediate lengths, then write a short note.
3. Draft a formalization report on the library of reductions.

*Kill:* if the completeness theorem is found in the literature, drop item 2 and keep item 3.

### B. Map the barrier

Notebook: [programs/B.md](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/programs/B.md). Goal: theorems that say which information cannot force a solution, so that no further time is spent on it.

1. Prove facts 1 and 2 above and the [sign lemma](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/HardPrimes.md) in Lean.
2. **Pseudo-prime models.** Construct data that satisfy every local condition, every sign condition and the full exclusion up to index $T$, but contain no solution. Start with odd squares ([Elsholtz–Tao, Prop. 1.6](https://arxiv.org/abs/1107.1010)), then non-square composites in the six Mordell classes, treated as if prime. If non-square composites without solutions of Type I or II exist, any proof must use the primality of $p$ beyond local and sign data. Record exactly what extra information they lack.
3. **Hard-prime suite.** Maintain primes with the latest first Type II index ([hard_primes.py](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/scripts/hard_primes.py)). Every proposal of types G or X is tested there first.

*Kill:* none. This program produces results whether or not the conjecture is proved.

### C. Search for a guarantee

Notebook: [programs/C.md](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/programs/C.md). This is the only program aimed at the full proof. It accepts only proposals of types G and X. Direction 2 was killed on December 14; directions 1 and 3 remain.

1. **Exact positivity (X).** Classical existence theorems for every prime, such as sums of two or three squares, come from exact formulas: representation numbers equal class numbers or divisor sums of a character, which are positive by identity. Find whether a natural weighted count of Type I or Type II solutions equals such a quantity. First milestone: compute the counts of each type for all residual primes below $10^6$ and test them against class numbers $h(-kp)$, $h(-4kp)$ and representation numbers of small forms. *Kill:* no exact relation among the natural candidates after that test.
2. **Guarantee from primality (G).** *Killed December 14:* [B2](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/programs/B.md#december-14-2026--b2-first-milestone) found that below $10^7$ every non-square composite in the six classes has a coprime Type I or II hit from the same tests, and no odd square does, so success tracks non-squareness, not primality (finite evidence). Original text: program B.2 decides whether primality is essential. If it is, look for structure that exists only for primes, such as splitting in a fixed cyclotomic field, Gauss and Jacobi sums, and the explicit factorization of $p$ in $\mathbb Z[\zeta_{24}]$. The structure must give a **fully factored** integer $N$ with a divisor in the exact class required by (D). Representations used only for their signs are type S and are rejected. *Kill:* the first milestone of B.2 shows that composite inputs behave like primes, or a candidate only gives signs.

3. **A correspondence without a moving modulus (G).** Find a correspondence in which the congruence of the forms picture becomes an inequality, so that reduction theory or a pigeonhole argument forces a solution, as in Fermat's two-square theorem. Paper mathematics. *Kill:* every candidate still leaves a congruence whose modulus depends on the solution.

## Round protocol

1. Choose a milestone from a program. Write the gate sentence and its type.
2. State the expected outcome and the kill criterion before starting.
3. Do the work. Lean proofs, paper arguments and computations stay labeled separately.
4. Have a different agent try to refute it.
5. Update the program notebook, [DeadEnds](https://github.com/cktang88/erdos-strauss-conjecture/blob/5372158ebf4ea842839a37955c89f2df882e4534/research/DeadEnds.md) if anything died, and the queue. Do not open a new research note unless the milestone asks for one.
6. Every fifth round, write a retrospective in the notebook: which milestones moved, which were killed, and whether the program should continue.

## Computation

A finite check proves nothing about all primes; the conjecture has been verified by computer far beyond any range used here without being settled. Computation has two legitimate jobs only:

1. suggest the exact statement to prove, as tables suggested the classical formulas for sums of squares;
2. kill a false lemma or a milestone before anyone spends time proving it.

A round that consists only of computation counts only if it kills a milestone or a candidate lemma. Results that rest on finite data are labeled as such, and a direction killed on finite data is a judgment, not a theorem.

## Measures of progress

Count only these:

* milestones completed or killed with a recorded reason,
* new theorems of types G, B or X,
* an infinite set of primes proved, not defined by residue classes and not already in the literature,
* deliverables from program A.

Do not count declarations, notes, equivalences, finite checks or controls.
