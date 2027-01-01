# Ranked work queue

Updated December 31, 2026, Chicago. [Program](PROGRAM.md) · [Agent protocol](AGENTS.md) · [State](STATE.md) · [Exact rewrite goal](ESC/Refinement.lean) · [Sources](research/Literature.md) · [Reviews](research/reviews)

## January 1 UTC · After the signed-packet result

[Sign propagation](programs/C.md#january-1-2027-utc--c3-positivity-of-an-odd-packet) and [many eligible offsets](programs/C.md#january-1-2027-utc--c3-sparse-signed-certificates-at-many-gcds) pass the separation tests. The next unresolved question is how to force a positive margin at some offset for an arbitrary prime. Compare a proposed rule with the exact aggregate ambiguity and the two hard inputs where the ordered-prefix checks found no certificates below 200. A signed average over primes does not settle the fixed-input question.

## January 1 UTC decision

The [single-target C3 test](programs/C.md#single-target-norm-test) separates the target from full coverage. Next exploit relations among omitted terms. A useful result must give a pointwise inequality on an infinite family and identify what is gained over charging every omitted frequency at its worst sign.

## December 31 decision

**Follow-up on [C1 and C3](programs/C.md#december-31-2026--c1-exact-positivity-from-sign-changes-on-an-orbit).** Test whether a pointwise bound can keep the largest signed terms of the norm count at its prescribed target. Full support is unnecessary and the current absolute bound misses all three hard primes at $q<200$. The signed walk does succeed on selected rows of all three. The open step concerns inputs where neither guarantee works.

**Keep C1 and C3 in their current order.** [B4](programs/B.md#december-31-2026--b4-bounded-character-orders-in-a-quickii-row) rules out certifying an individual QuickII row solely by simultaneous agreement with the target under all characters of order at most $p^{1/15}$. Many rows give false positives for almost all primes, and for every sufficiently large prime assuming Dedekind GRH. The [three hard-prime checks](programs/B.md#finite-controls) give concrete examples. A proposed selector can still use additional information to exclude such rows. No pointwise existence argument emerged from family 389.

## December 27 decision

**No change to the ranking.** [Family 387](research/Literature.md#december-27--family-387-leading-coefficients-artin-holomorphy-and-synthetic-cohomology) (full Birch and Swinnerton-Dyer, Artin holomorphy, synthetic arithmetic cohomology) was rejected at the gate (types D, U, S, A) and is recorded in [DeadEnds](research/DeadEnds.md). Counts of solutions are Dirichlet divisor sums, not $L$-values of abelian varieties, so C1 gains no candidate. Synthetic Riemann–Roch supplies no lattice in which the moving class becomes a size condition, so C3 is unchanged.

## December 21 decision

**Add a control to the gate.** Before any type G or X round, state where the mechanism uses a denominator prime to $j$, and check that it fails at the [numerator controls](programs/B.md#december-21-2026--b2-second-milestone-and-b4-numerator-models) $(8,241)$, $(12,1129)$, $(12,2521)$, $(16,83449)$, $(20,2763601)$. C1 candidates must vanish there. The B4 entry needs an independent review.

## December 20 decision

**No change to the ranking.** [Family 386](research/Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction) was rejected at the gate (types D, U, S, A) and is recorded in [DeadEnds](research/DeadEnds.md). C1 and C3 stand as written below. One addition: the sign lemma in B1 is Bright–Loughran's Corollary 1.3 (Yamamoto 1965) and must be credited, and B4 should note that their theorems show the Brauer–Manin pairing cannot forbid a solution, which is the opposite direction to the barrier B4 asks for.

## December 15 decision

**C3 remains open.** [Family 385](programs/C.md#december-15-2026--c3-testing-family-385) fails as a direct transfer. Common rescaling already forces the common prime that Beal would give. In each of the three hard cases the local and archimedean matrix measurements agree on two forms with opposite decisions. The powerful-shift implication also fails on an infinite square model satisfying the two bounded exclusion tests. See the [review](research/reviews/Family385.md).

1. **C1, exact positivity.** This is the next open test with a clear rejection criterion. Specify the proposed count, symmetries, weights and comparison functions before computing. Require the same law at prime and composite nonsquare inputs and zero on the coprime square controls. If the natural candidates fail, close this test. A correlation would not give a proof.
2. **C3, a different correspondence.** Reopen the height approach only with an explicit reason why failure of every choice implies additional conditions on the marked form. Verify that the proposed measurements separate the paired matrices and explain which hypothesis fails in the square model. Even separation alone would leave the existence step.
3. **B1 and A1** remain independent deliverables. Neither closes the conjecture. Retain the [program gate](PROGRAM.md#the-gate) for all future rounds.

## Reassessment on December 14

**This queue is now driven by [PROGRAM.md](PROGRAM.md).** Work is chosen from the milestones of programs [A](programs/A.md), [B](programs/B.md) and [C](programs/C.md) after the gate check. The assignments below are kept for reference. Retired approaches are listed in [DeadEnds](research/DeadEnds.md).

**First program round (B2).** Below $10^7$ every non-square composite in the six classes has a coprime Type I or II hit from the same tests as the primes, and no odd square does. Direction C2 (structure that only primes have) is killed. See the [B notebook](programs/B.md#december-14-2026--b2-first-milestone). Open next: [C3](programs/C.md#december-14-2026--c3-set-up), a correspondence that removes the moving modulus (paper mathematics); C1 on primes and composites together; B1.

**The test for every task.** At a prime given in advance, the task must use the failure of **all** Type II choices and choose its parameters from $p$ before any triple is known. A new identity, an equivalent reformulation or a check at a prime with an early Type II hit does not pass.

**What the hard primes show.** [HardPrimes](research/HardPrimes.md) finds that at the three hardest primes examined, 52 of the 62 indices before the first Type II hit have $M+i$ built only from quadratic residues modulo $p$. A paper lemma shows that reciprocity then rules out the second test at that index. A large least nonresidue does not delay Type II. In three windows of width $2\cdot10^9$ near $10^{10}$, $10^{12}$ and $10^{14}$, every residual prime with least nonresidue above 47 hit by index 20. By Burgess's bound (paper argument, not in Lean) the lemma's obstruction applies to at most $(1/2+o(1))$ of the QuickII range for large $p$. Where the larger subgroup obstruction is absent, hits occur at 78–86% of a simple size model, and no other obstruction appeared in aggregate counts.

**Consequence.** Our guaranteed inputs (negative primes, Jacobi symbols, norm forms, the Mordell classes) have so far decided only the character modulo $p$, which is the lemma's Jacobi condition. A proof must instead force a divisor into one **exact** residue class modulo $q$ for the given $p$. Averaged over $p$ the number of such hits is only polylogarithmic, while known pointwise methods have power-size errors. None of the reformulations in this repository addresses that step. That a further character result cannot close the gap is a heuristic, not a theorem.

| December 13 assignment | Uses failure of all Type II? | Chooses from $p$? | Decision |
|---|---|---|---|
| 1. Two positions of a negative prime | Only through the positions and signs of $q$ | No | Retire: sign information only |
| 2. Change $e$ by $4a$ or $4a^2$ | No | No | Retire unless it yields an explicit descent |
| 3. Challenge the prime sources together | No; controls have Type II hits | No | Retire |
| 4. Change the determinant | No | No | Retire: reparametrization |
| 5. A different shortening operation | Not yet | Not yet | Park until it names an exact residue mechanism |
| 6. Refresh and review | — | — | Keep, minimal |

**Next steps that pass the test.**

1. **Build harder test primes.** Impose the splitting condition of the [lemma](research/HardPrimes.md#the-obstruction-that-does-delay-type-ii) for many consecutive $q$ to get primes whose first Type II index exceeds 30. At each one, record the smallest Type I parameters. If Type I also first succeeds late at the same primes, the two branches fail for one shared reason and the Type I fallback offers no leverage.
2. **Formalize the sign lemma.** It is a short consequence of Jacobi reciprocity and would put this barrier in Lean next to [GlobalII.negative_prime](ESC/GlobalII.lean).
3. **Accept a new mechanism only if it controls an exact residue.** It must explain, for the given $p$, why some divisor of $(M+i)^2$ lies in the class $-(M+i)$ modulo $4i-1$, or why some divisor of $4a^2d+1$ is $-p$ modulo $4ad$, and survive the signature primes in [HardPrimes](research/HardPrimes.md). Until a proposal states such a mechanism, further broad six-agent rounds are not recommended.

## Strategy after the two norm tests (December 13)

**The pointwise question.** At $p=4M+1$ as in [PairedNorm.conjecture_iff](ESC/PairedNorm.lean), construct $s,a,d,A>0$ with $p+s=4Aad$ and $s\mid4a^2d+1$. We have two guaranteed inputs. [PrimeSeed.supply](ESC/PrimeSeed.lean) gives negative primes splitting a chosen determinant. [PairedNorm.split](ESC/PairedNorm.lean) gives $M=i+j$ and $c^2=p+12ij$ after the exits. The two inputs have yet to yield a compatible factorization.

**Reassessment.** Stop raising a length cutoff. The [first six investigations](research/reviews/Scale.md) eliminated a universal bound of five for the unscaled rule and identified a fixed invariant behind the two CRT moves. The extra coordinate [rescues the two misses](research/ScaledFrame.md) but has its own failures. Searching a longer list of transformations with the same invariant, or reproducing these failures at larger inputs, would leave the same question. A useful next result must produce an integer choice from $p$, or eliminate a proposed general principle with an exact obstruction.

## Ranked next assignments

1. **Use the failure of all Type II choices.** A prime $q$ from [PrimeSeed.supply](ESC/PrimeSeed.lean) for $L=3$ is $2\bmod3$ and avoids $12ij(i+j)$. [DistinctRows](research/DistinctRows.md) puts it in two different positions $q\mid p+t$ and $q\mid pt'+1$. Impose these two congruences on the split $c^2=p+12ij$ and on the lift $b^2\equiv-3p\bmod q$. The concrete test is whether a failed division on one of these positions forces a divisor on the other. Work with the actual integer quotients. An identity modulo $q$ such as $b^2+3c^2\equiv36ij$ gives no extra condition by itself.
2. **Change the complementary factor $e$.** The [shears](research/Shear.md) preserve $e$ and $K_e=(pe+1)/(4a)$, and fail for the entire slice $e=p-2$. Try an operation changing $e$ by $4a$ or $4a^2$ and transporting a divisor across $K_{e+4a}=K_e+p$. Use $se=4a^2d+1$ and the two signed factors from the [determinant-two matrix](research/PairedNorm.md). Require a descent or an explicit zero remainder. A successful move must also explain why the new $d$ contains a negative prime.
3. **Challenge the available prime sources together.** [PairedNorm.outside](ESC/PairedNorm.lean) excludes every prime drawn solely from $12ij(i+j)$. The negative primes from $c(c-1)(c+1)$ miss all solution gcds at 67369. The absolute matrix entries offer none at 695689. Test whether they can fail together, including all norm representations, using the [extended replay](scripts/scaled_frame.py). For a proposed prime $q$, test only $X$ divisible by $q$. In the [normalization](research/LengthMiss.md), a common factor divisible by $q$ requires $q\mid N$ and $q\mid X^2/N$. For a positive result require a choice before any triple is given.
4. **Test a determinant change, including the lift.** [FormExchange](research/FormExchange.md) supplies an exact search after QuickII failure. The [scaled product equation](ESC/ScaledFrame.lean) reads $pL+b^2=qd$ with $q+t^2=4AaL$. The special pair $(3,2)$ already fails in the remaining implication. Vary $L,t$ in response to the two positions in task 1. Rule out simply changing a basis inside one class by the [lattice controls](research/MarkedLattice.md).
5. **Seek a different shortening operation.** The [directed stages](research/Directed.md#the-first-negative-prime-and-the-two-possible-changes) sometimes require three negative occurrences. A useful rule would produce one of the required primes and shorten a decomposition using the actual arithmetic of $p$. [Prime automata](research/PrimeAutomata.md) obstruct exact decisions on the earliest row. They do not obstruct selection of an arbitrary solution.
6. **Refresh, review and reprioritize.** Compare revision dates with the [latest scan](research/Literature.md). Favor new pointwise results. Check each proposed rule at 67369 and 695689 and state explicitly that both have QuickII hits. Keep kernel proofs, paper arguments and computations separate. Have a different reviewer examine each completed assignment.

## Earlier strategy after testing six constructions

**Open goal.** At a prescribed prime $p$ remaining after the Type II tests, build a triple of unit fractions summing to $4/p$. The [new Lean reduction](ESC/MixedFrame.lean) allows different signs of an inverse at different prime powers. It gives a family on arbitrarily large primes in the class 1 modulo any prescribed modulus. A solution for a prescribed prime is still missing.

**Decision.** Concentrate on building the two signs from $p$. The construction at $225289$ reaches a length the conventional inverse provably misses in the finite comparison. The [separation theorem](research/MixedFrame.md) explains the advantage for fixed data. Its progression starts from chosen parameters. Reversing that progression or simply checking larger ranges does not address the remaining existence problem.

### Prior assignments and original tests

1. **Select the two sign factors from the input.** Use the [CRT start](research/MixedFrame.md#starting-with-a-prescribed-prime). It gives $s=r(2ab-1)/h$, $(2ab)^2\equiv1\bmod s$ and $4a\mid p+s$ before a solution is known. For $L=1$, $a\ge2h^2$ ensures $s>b^2$. The missing step is to achieve $Ls-b^2\mid(p+s)/(4a)$ with positive difference. Vary $h$ as well as $r$. Test how the remainder changes when replacing one factor at a time. Require either a decreasing quantity or a proof that some available factor yields zero. Taking $h=L=1$ fails already at 1201 and 2521.
2. **Try the other order of construction.** Start with $pL+b^2=(4AaL-1)d$ so the last division is automatic. Now $s=(d+b^2)/L$ must split between $2ab-1$ and $2ab+1$. Try exchanging a factor of $4AaL-1$ against one of $d$ while preserving $4AaL-1\equiv-1\bmod4aL$. Use [MixedFrame.redundant](ESC/MixedFrame.lean) to drop $b^2\mid AaL^2$ whenever QuickII fails. A new rule must predict the split before testing a completed Type I certificate.
3. **Challenge the small-length conjecture.** Try to disprove the stronger assertion that some $L\le3$ suffices. The [exhaustive check](scripts/mixed_frame.py) gives exactly one mixed witness at $225289$, with $L=3$ and $s=375$. Test the constraints from its two prime powers. A genuine miss requires all denominators, including the larger one. If a miss exists, test the [opposite factors](research/Pivot.md#the-two-opposite-inverses). [HalfPivot.ordinary](ESC/HalfPivot.lean) already excludes cases with both factors dividing $X$ under full QuickII failure.
4. **Give the directed construction a reason to shorten.** [Directed.criterion](ESC/Directed.lean) supplies equal leaves without reversing a split. The [first successful enlargement](research/Directed.md) requires one of two explicit quotients to be an available prime. Test a choice driven by $p$ that enforces that prime condition. The one-round shortcut fails at 3889. A common refinement with a supplied endpoint is insufficient.
5. **Reopen only with new input.** Arbitrary products and inverses of all three matrix families miss every direct transfer at [18481](research/GaussianPaths.md#multiplying-the-forced-matrices-even-with-arbitrary-inverses) under the stated local hypotheses. [Vieta decoding](research/PrimitiveOrbit.md) admits infinitely many false positives. [Rational diagonal merges](research/Diagonal.md) are impossible for odd primes. Revisit a route only if a new operation breaks the proved restriction or an independent seed forces its missing condition.
6. **Refresh and reassess.** Check the [latest scans](research/Literature.md) and [reviews](research/reviews/Directions.md). Distinguish a new construction for the same row from a new solution for the same prime. Prioritize an input-driven existence argument over more reparametrizations, new bounds or validation counts.

## Previous strategy using a long offset

**Open.** At a Mordell prime $p=4M+1$, assume [QuickII](research/Remaining.md) fails. The exact remaining implication is to supply some prime nonresidue $q$, $p+s=4qW$, $0<s<p$ and $r\mid W^2$ with $s\mid4qr+1$. This follows from [ReflectMark](ESC/ReflectMark.lean) because the direct alternative implies QuickII. Equivalently use the [remainder pair](research/RemainderPair.md) or [scaled identity](research/DyadicSupport.md).

**Decision after [six fresh investigations](research/reviews/Quotients.md).** A proposed offset is now easy to verify. The bottleneck is choosing one without assuming a solution. [LongRemainder.conjecture_iff](ESC/LongRemainder.lean) gives the full reduction under FourthResidual, QuickII failure and Sparse. Find
$$
t>p,\qquad t\equiv3\bmod4,\qquad K=(p+t)/4,\qquad H=t-(pK\bmod t),\qquad H\mid K^2.
$$
There is no sign requirement. [NegativeOffset](ESC/NegativeOffset.lean) separately permits a negative offset with no length requirement. No prime with full QuickII failure is known to this project. Tests at actual primes assess local implications, with Type II available elsewhere.

**What would change the assessment.** Produce an offset for the residual prime from data guaranteed before choosing any solution, or derive incompatible consequences from misses on different offsets. A new equivalent formula, a higher finite cutoff or a count that cannot see the specified residue would leave the bottleneck in place.

### Earlier proposed tests

1. **Force a divisor while changing the sum.** When $K$ increases by one and $K'$ decreases by one, the two remainders [cannot both divide the same sum](research/Neighbor.md). Retire a one-step transfer at fixed sum. Instead take $N=p+n=K+K'$ odd, $n>0$ even. For odd $0<v=K-K'<N$ the target $H=nN-v^2>0$ dividing $N$ gives a solution with third denominator $p(pm+1)/4$ where $m=N/H$. Indeed $4KK'=H(pm+1)$, and $KK'$ is even. Thus $m\equiv7\bmod8$ automatically. This is a sufficient route. Keep even sums available if odd sums cannot be forced.
   * For $m\equiv7\bmod8$ dividing $N$ test whether $(N/m)(mn-1)$ is a square. Use variable $m$ beyond the [small reciprocal tests](research/SmallRoot.md). A single fixed $m$ returns to factoring $pm+1$.
   * Couple $m,m+8$ by setting $N=A m(m+8)$ with $A$ odd and $N>p$. After removing the shared $A$ the two square tests have factors $(m+8)(mn-1)$ and $m((m+8)n-1)$. They are odd and differ by 8, hence coprime. Their squarefree parts cannot both equal that of $A$, since two coprime integers with the same squarefree part are squares and the only positive squares differing by 8 are 1 and 9. Test whether the global exclusion of opposite divisors on the direct rows $(p+m)/4,(p+m+8)/4$ can force **one** match across these choices. Stop if the proposed argument uses only coprimality or assumes the factorization of a successful $A$.
2. **Force [two returns](research/TwoReturns.md) with one source set.** For $D$ the divisor residues of $K$, the counts with $pa$ and $-p^2a$ in $D$ sum to more than $\#D$ at 69001 and 82009. Seek a source set $B$ guaranteed by the arithmetic, possibly smaller than $D$. At fixed integer labels $a,x,y$ compare factors of $pa-x$ and $p^2a+y$ over the eligible rows. Prove a lower bound for the two counts in one row or a sum over matched rows. Choosing $B$ from the successful overlap assumes the goal.
3. **Change the shared input across offsets.** [NestedDivisors](research/NestedDivisors.md) defeats arbitrarily many nested labels on the same negative rows. Test labels related by complementary factors across different values of $K$ with a guaranteed transition to a new label. Require an arithmetic reason to leave the obstructed chain. At $t=115$ all product ranks at powers of the target and all orbit counts agree for 179089 and 198409, yet only one has the marked quotient. Retain the integer labels.
4. **Allow an unbounded common factor.** [ProperSplit](research/ProperSplit.md) forces both factors to take part of the large cofactor in a progression, even with unrestricted coordinates at bounded $u,d$. Check whether a prime from [ReservePrime](research/ReservePrime.md) can force such a split with $d$ varying with $p$. The simultaneous impossibility at bounded parameters is conditional on Schinzel H for Type I. Do not treat it as unconditional.
5. **Seek genuinely different arithmetic data.** [TwoRepresentations](research/TwoRepresentations.md) obstructs a finite list of rational choices from two primitive representations at the same shift. [RationalScale](research/RationalScale.md) fails on all 116 mixed ratios at 39769. Test a gcd joining two distinct shifts only if its divisibility and sign can be predicted independently. Retire the two same-shift rational and single-source mixed-ratio strategies as universal rules.
6. **Refresh the [primary sources](research/Literature.md) and reassess.** Prioritize a proof of interaction between different offsets at a fixed prime, or an independent way to force a specified residue. Compare revisions, locate the exact statement and check its hypotheses and Lean axioms. Drop any line that keeps returning to independent local counts without a selection step.

## Decisions from the restart

* [Six investigations and independent reviews](research/reviews/Rethink.md) retire the fixed radicands, the proposed integer-scale prime induction and the unmarked product tensor as universal strategies. These examples all have solutions.
* [Two copies versus one](research/MovingOffset.md) proves a prescribed-offset separation on paper with a [checked collision estimate](ESC/Ternary.lean). Full coverage also forces Type II. An improved average could leave every hypothetical prime in the remaining case untouched. Resume only if the method distinguishes the quotient from the product **at the same target**.
* Universal rational assignments from the primitive pair are no longer the top task. The lower bound in [QuadraticMenus](research/QuadraticMenus.md) gives a large actual family defeating every fixed menu under the stated unit-square restriction. It does not impose failure of all Type II searches.

## Reassessment after the seed tests

* [Both roots and both signs](research/SeedSupply.md) at 8803369 miss every completion even with arbitrary mixed powers. QuickII succeeds at index 27, so this refutes the unconditional shortcut only. [Unrestricted lifts](research/SeedLift.md) permit the auxiliary gcd conditions even with no norm hit. The [two gcds at 21079081](research/SeedIdentity.md) work, but unrestricted matching can be reconstructed from a solution. Resume only with an independent selection rule.
* [Small trials](research/SeedSmall.md) amount to primitive $u\le3$ on paper. The new equivalence keeps $u$ free. At 8803369 only the smaller negative prime in the specified linear form can be reserved. At 418849 only the larger works. Preserve both choices.
* [The modulus 56 controls](research/reviews/Reserve56Lean.md) rule out reducing 27 to 9. At 14544721 and 4415401 the two [exceptional factorizations at 15](research/reviews/Reserve56.md) coexist. The [script](scripts/reserve_cover.py) also rules out rescuing either example with $7p+2$ or $2p+7$. Both primes admit Type II. Adding more fixed rows without using the exclusion is low priority.

## Latest reviewed decisions

| Work | Decision |
|---|---|
| [Equivalence](research/reviews/ReservePrime.md), [divisor count](research/reviews/ReserveCover.md), [56](research/reviews/Reserve56.md), [Lean](research/reviews/Reserve56Lean.md) | Proofs checked for the free choice of positive coordinate, the two-factor overlap and the explicit list when 27 divides the form. The classification at 15 is on paper. |
| [Supply](research/reviews/SeedSupply.md), [lifts](research/reviews/SeedLift.md), [matching](research/reviews/SeedIdentity.md) | Fixed roots fail before complete exclusion. Unrestricted matching still requires an independent construction. |
| [Orientation](research/reviews/SeedCharacter.md), [small trials](research/reviews/SeedSmall.md), [exclusion](research/reviews/SeedExclusion.md), [Lean](research/reviews/SeedLean.md) | Corrected the class at two to 7 modulo 8. Verified the conditional repairs at 5 and 6 and the divisible branch of the two-gcd construction. |
| [Rotation](research/NormRotation.md) and [review](research/reviews/NormRotation.md) | Lean supplies three distinct nonresidues in every class. Seven on paper. The positive-only list fails at 3072001. A difference gives the successful prime 109. |
| [Two progressions](ESC/TwoResidues.lean) and [review](research/reviews/TwoResidues.md) | Kernel proof of the one-copy failure at 120121 for 19 and successes for 23 and 37. The signed list still misses the least reciprocal offset at 21079081. All examples here admit Type II. |
| [Sign comparison](research/SignStrategy.md) and [review](research/reviews/SignStrategy.md) | Two Lean inductions identify every nontrivial multiplicative sign obeying the specified shifts with the true character below $p$. The span comparison is on paper. Retire positive enrichment by itself. |
| [Unrestricted dual factors](research/FullExclusion.md) and [review](research/reviews/FullExclusion.md) | Reflected rows fix the old 8761 example. Unrestricted positive dual factors contain a trivial tail realizing all needed positive classes with auxiliary signs. |
| [Large prime shifts](research/Augmented.md) and [review](research/reviews/Augmented.md) | An isolated prime $p+4j>2(4j)^3$ adds no useful coordinate. Keep the extra conditions for composite shifts. |
| [Odd exponent rows](research/OutsideRoute.md) and [review](research/reviews/OutsideRoute.md) | At $s=3$ use an actual negative-symbol factor. The cyclotomic blocks alone cannot cover the seven odd rows in the stated template. |
| [Binary carries](research/PointwiseStrategy.md) and [review](research/reviews/PointwiseStrategy.md) | A full set of projected classes with no opposite pair in $K$ can still lead to a solution in $pK$. Preserve that distinction. |

## Completed and reviewed

| Work | Decision |
|---|---|
| [Least-target obstruction](research/NeutralSpan.md) and [referee](research/reviews/NeutralSpan.md) | The 8761 separator has eleven negative primes. The two necessary deletions and the complete calculation are outside Lean. Retire the unconditional restricted rule. |
| [Projection](research/ProjectiveTensor.md) and [complete columns](research/AllColumns.md) | Lean checks the product rule, normalization, reciprocal formulas and concrete certificates. Two independent finite calculations separate one, two and three offsets. The least-nonresidue spanning claim remains open. |
| [Two-row criterion](research/DualWindow.md) and [classification](research/reviews/DualClassification.md) | Retire simultaneous universal coverage with the same $G$ as an unbounded strategy. Only eleven offsets and twenty pairs qualify. The window test for selected factors remains useful. |
| [Variable index](research/VariableCenter.md) and [isolated Farey lift](research/FareyTransfer.md) | At 297049 all indices dividing $M$ miss both rows. The infinite family uses Dickson. The separate sieve argument isolates a lift in arbitrarily long windows. Avoid assuming local propagation. |
| [Scaled gap](research/DyadicSupport.md), [prime-power pivot](research/PivotPath.md) and [norm](research/NormDescent.md) | Checked sufficient constructions and a top-level equivalence. The [scale inverse](research/reviews/DyadicSupport.md) explains why common scaling cannot repair a nonmatch. |
| [Shared signs](research/SharedLabel.md) and [review](research/reviews/SharedLabel.md) | Lean verifies the common assignment, cycle, determinant and bit test. Paper application of OpenAI's modular bound with an interpolation improvement. |
| [Pivot test](research/TensorHeight.md) and [two levels](research/FareyPath.md) | Lean gives path forcing and exact Type II exclusions. Existence of the path remains open. |
| [Fixed determinant](research/MarkedSpectrum.md) and [finite places](research/AdelicPair.md) | Retire unrestricted multiplicative compression. The actual two-pair block at 3529 retains full rate but misses. |
| [Both orientations](research/ForbiddenPair.md) and [offset 31](research/InverseCenter.md) | Checked determinant-one exclusions and a pointwise solution family for any nonresidue factor of the prescribed cofactor. |
| [Remainder pair](research/RemainderPair.md) and [review](research/reviews/RemainderPair.md) | Lean equivalent under Type II exclusion. The $a\le14,c\le2$ rule fails at 991201. Normalization and control examples are outside Lean. |
| [Numerator](research/Numerator.md) and [unrestricted rows](research/reviews/FreeRow.md) | Lean proves a single divisor test for $A/p$ at every coprime numerator. The diagonal $q=p$ recovers Type II only as a divisor test. |
| [Short reflection](research/ReflectMark.md) and [least prime](research/LeastSupplier.md) | Exact reflected orientation in Lean. Independent triples show opposite exponent requirements at 2521 and 196081. |
| [Forced divisor](research/WordMove.md) and [joint windows](research/JointRow.md) | Lean gives actual solutions under factor hypotheses. Six factors in the stated classes can miss. The cofactor refinement is on paper. |
| [Retaining a prime](research/CarryPrime.md) | A successful one-copy label cannot contain either whole initial value. Both can be prime at 1009 with $q=43$. |
| [Frozen places](research/PrimeSupply.md) | Reviewed paper obstruction using polynomial families. Lean checks the height lemmas only. |
| [Common row](research/SquareRow.md) and [short form](research/ResidualMark.md) | Both equivalent to the full conjecture in Lean. The one-copy variant is sufficient. No uniform choice of prime established. |
| [Least target](research/Minimum.md) and [unique label](research/UniqueMark.md) | Vieta descent rules out two positive labels at the same divisor. The [interval of all targets](research/reviews/Minimum.md) remains on paper. |
| [Moving a mark](research/Move.md) and [replacing a factor](research/Reuse.md) | A unit error can cost a quadratic increase. Bounded replacements can fail at all positive multiples with bounded shifts, even for solvable primes. |
| [Two signs](research/DoubleSign.md) and [global profile](research/GlobalMark.md) | Exact overlap checked. Arbitrarily many wrong suppliers and the simultaneous profinite obstruction are paper results. |
| [Shared norm](research/ParityMove.md) | Lean forces an ordered pair given full coverage of the allowed classes by a shared divisor. That coverage remains an assumption. |
| [Two moduli](research/TwoModuli.md), [extension](research/reviews/TwoModuliExtension.md) | Separate cofactors still leave a positive proportion on the starting progressions for actual lifts with $m\le C\ell^\delta$, $\delta<1/2$, on paper. Drop this as a standalone strategy. This gives no density estimate in Core. |
| [Exceptional surface](research/reviews/SurfaceDescent.md) | Lean constructs an unbounded Pell family at 7. Composite labels may have mixed orientations. No primality theorem. |
| [Changing coefficient](research/reviews/VariableForm.md) | Coupled negative primes can be forced with a split seed. Their signs do not force the right divisor. |
| [Slope cover](research/reviews/GlobalCover.md) | The capacity estimate can be sharp. Further use needs a reason prime factors cannot be assigned independently. |
| [Rational escape](research/reviews/FiniteEscape.md) | Schinzel H obstructs every fixed menu of rational denominators. The affine case uses Dickson. Lean checks arithmetic parts only. |
| [Joint moments](research/reviews/PointwiseMoment.md) | A positive majorant on the whole unit period pays for the square obstruction. The paper argument leaves room for signed cancellation using the actual primes. |
| [Splitting](research/reviews/SplitPrime.md) | Lean supplies candidates at every prime 1 modulo 8, yet 225289 defeats all square coefficients. No more square-class cutoff runs. |
| [Origins](research/reviews/Origins.md), [exchange](research/reviews/Exchange.md) | Both branches now start at smaller nonsquares in Lean. The intermediate $N$ need not decrease. The smaller source retains the ordered pair. |
| [Sparse places](research/reviews/SparsePlaces.md), [Cartesian product](research/reviews/LocalProduct.md) | Building on Pasky, a paper construction gives independent positive-dimensional choices at every place with all seven families missed. It is not a counterexample over the integers. |

## Previous norm round

| Reviewed work | What changed |
|---|---|
| [Lists](research/reviews/ExceptionLists.md), [arithmetic](research/reviews/ElevenBranch.md) | Lean handles all multiplicities, including arbitrary neutral factors and odd repetitions of 23. The equivalence leaves two prime classes. |
| [Type II transfers](research/reviews/ElevenRescue.md), [cofactor limit](research/reviews/RootLimit.md) | Both roots handled at 89 and 37 under different hypotheses. Of 2,182 fixed norm misses below $10^9$, the five Lean tests apply to 73. All 15 families can survive offsets 19 and 23. One example lies beyond the survey. |
| [Prime parity](research/reviews/NormParity.md), [general parity](research/reviews/AllParity.md) | Distinct classes and a unit filter recover the full norm criterion. The conjecture uses the original size and sign conditions. |
| [Chains](research/reviews/NormChain.md), [translation](research/reviews/NormSwitch.md) | Under Core and failure of First, no three matching divisors form a strict chain and at $u=1$ no two do. This says nothing on a miss. Translation with a common divisor is exact. The obstruction from large radicals for fixed lists assumes Schinzel H. |
| [Sparse inverse hits](research/reviews/InverseSum.md) | The paper estimate gives relative density zero among primes for primitive ordered short hits with $du\le(\log X)^\kappa$ on $(X,2X]$ for $0<\kappa<2\log 2-1$. No claim about density inside Core. |

## December release follow-up

| Independent reviews | What changed |
|---|---|
| [Norm criterion](research/reviews/NormDivisor.md), [choice growth](research/reviews/Toggle.md), [arithmetic realization](research/reviews/NormGrowth.md), [survey](research/reviews/SafePrime.md) | Lean decodes any target divisor, enforces the joint factor budget and proves a sufficient growth theorem. The list and parity criterion from that round are now proved in Lean above. Six safe primes found matches at 592 of 1,732 inputs. |
| [Inverse rectangle](research/reviews/Dedekind.md), [offset gaps](research/reviews/Periods.md), [optimal Mordell cutoff](research/reviews/Seven.md), [equivalence](research/reviews/Frontier.md) | Lean checks the arithmetic of the rectangle and the strict $+8$ bound, with a counterexample to $+9$ under the local hypotheses. The stronger $+11$ result for the full branch and the analytic pair count are on paper. |
| [Heights](research/reviews/Heights.md), [tensor](research/reviews/ArithmeticTensor.md) | Conditional affine escape and a checked obstruction to separate label permutations. |
| [Orientation](research/reviews/LargeGLean.md), [window](research/reviews/GWindow.md), [indices](research/reviews/GIndex.md), [sweep](research/reviews/Sweep.md) | Five choices, direct least inverse residues, exact cofactor and exclusion of the zero index at the first four marks. |

## Earlier December 12 work

| Reviews | Outcome |
|---|---|
| [Unitary normalization](research/reviews/Unitary.md), [small roots](research/reviews/SmallRoot.md), [two occurrences](research/reviews/Encounter.md), [size bound](research/reviews/PrimeBound.md) | Exact criteria and restricted search, including overlapping factors at 11. At 7561 the same negative prime can be required twice. The cutoff constant 44 cannot be increased to 45 under the local hit hypotheses. |
| [Escapes](research/reviews/Avoid.md), [fresh-factor barrier](research/reviews/FreshBarrier.md), [switches](research/reviews/Switch.md), [external inputs](research/reviews/OpenAITransfer.md) | At least 27 distinct negative primes of size at least 127 per 127 indices. Neither factor count nor radical size forces the target. |
| [Mixing](research/reviews/Mixing.md), [tensor](research/reviews/Tensor.md), [CRT](research/reviews/Fiber.md), [cosets](research/reviews/Cosets.md) | CRT adds 183 inputs in the finite survey. The full family of nontrivial coset excess tests still has a complete miss under the stated local restrictions. |
| [Signed sums](research/reviews/LogScore.md), [lifting](research/reviews/ThreeLift.md) | Explicit conditional injection for ordered prime pairs and unconditional three-adic digit correction. Each needs a starting condition. |
| [Large supplied prime](research/reviews/LargeG.md) | Adeel's general enumeration at $q>6t$ leaves only the inverse orientation with $e=t$. Independent check on 11,465 pairs. The local corollary is on paper. |
| [Dual factor](research/reviews/DualFactor.md), [sieve review](research/reviews/DualSieve.md) | At $t\ge19$ the exact local bound $12z\le(t-1)(t-9)$ is checked, with equality at $t=67$. Sharpness at arbitrarily large offsets is a separate paper argument. |

## Earlier outcomes

| Reviews | Conclusion |
|---|---|
| [Root ordering](research/reviews/Leaves.md), [negative prime choice](research/reviews/Negative.md), [two positions](research/reviews/DistinctRows.md) | Two exact reductions. Equal offsets are excluded under the Type II failure hypothesis. At 2521 neither negative-prime row works with 11. |
| [Small offsets](research/reviews/SmallK.md), [prefix](research/reviews/Prefix.md), [large reciprocal offset](research/reviews/LargeK.md) | Both exceptional patterns can occur locally at 534601. A common $4d^2$ cutoff fails at 1449001. For $p=2479801$ and $q=1069$ no earlier reciprocal hit or fixed hit replaces the one at 7602023 with that $q$. |
| [Second prime](research/reviews/SecondPrime.md), [links](research/reviews/Link.md), [proper cofactor](research/reviews/Crossing.md) | Distinct negative factors and transfers between indices exist. The proper cofactor construction covers an infinite progression. None forces the needed sum at every prime. |
| [Both residues](research/reviews/Change.md), [ratio union](research/reviews/Union.md) | The first possible multiplier for the specified two-coordinate change is 7. The ratio experiment found no union miss in its sample. |
| [Continued fractions](research/reviews/Continuant.md), [amplification](research/reviews/PointwiseScan.md) | Cyclic rotations do not generally preserve the numerator. Separate row symmetries allow too few outputs for the proposed amplification. The asymptotic arguments are on paper. |

## Previous round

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
