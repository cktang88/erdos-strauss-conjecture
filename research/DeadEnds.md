# Dead ends

[Program](../PROGRAM.md) · [Gate types](../PROGRAM.md#the-gate)

One line per family of approaches. Each family either ends in statement (D) without a new guarantee, or is ruled out by one of the three facts in the [program](../PROGRAM.md#the-obstacle-stated-once). Reopen a family only with a proposal of type G, B or X that names what is new.

| Family | Representative notes | Why it stops | Gate type |
|---|---|---|---|
| Equivalent reformulations of the remaining step | [RemainderPair](RemainderPair.md), [LongRemainder](LongRemainder.md), [NegativeOffset](NegativeOffset.md), [ReservePrime](ReservePrime.md), [Numerator](Numerator.md), [Inverse](Inverse.md), [Leaves](Leaves.md), [Encounter](Encounter.md), [NormDivisor](NormDivisor.md) | Each is (D) in new coordinates | D |
| Supplying negative primes, signs and norm forms | [NormRotation](NormRotation.md), [PrimeSupply](PrimeSupply.md), [SeedSupply](SeedSupply.md), [SignStrategy](SignStrategy.md), [PairedNorm](PairedNorm.md), [DistinctRows](DistinctRows.md) | Controls only the quadratic character, which [HardPrimes](HardPrimes.md) and Burgess already handle | S |
| Starts that satisfy everything except the last division | [MixedFrame](MixedFrame.md), [ScaledFrame](ScaledFrame.md), [FormExchange](FormExchange.md), [MarkedLattice](MarkedLattice.md) | The remaining division is (D) | D |
| Moves, shears and descents | [Shear](Shear.md), [Neighbor](Neighbor.md), [NestedDivisors](NestedDivisors.md), [Exchange](Exchange.md) | The moves preserve the pool of divisors, or the descent can stall | M |
| Fixed formulas, menus and rational rules | [QuadraticMenus](QuadraticMenus.md), [TwoRepresentations](TwoRepresentations.md), [RationalScale](RationalScale.md), [LocalProduct](LocalProduct.md) | Mordell's obstruction: residue-class rules miss the square classes | R |
| Infinite families built by choosing the prime last | MixedFrame separation, [Shear](Shear.md) progression, ScaledFrame savings | Dirichlet chooses $p$ from the parameters, the reverse of what is needed | R |
| Counting, sieving and almost-all results | [MovingOffset](MovingOffset.md), [Dedekind](Dedekind.md), exceptional-set literature | Polylogarithmic expected count (fact 3) | A |
| Sign labelings, tensors and spectra | [SharedLabel](SharedLabel.md), [ArithmeticTensor](ArithmeticTensor.md), [ProjectiveTensor](ProjectiveTensor.md), [MarkedSpectrum](MarkedSpectrum.md), [AdelicPair](AdelicPair.md), [AllColumns](AllColumns.md) | The inputs are signs; constructing the required data is (D) | S, D |
| Matrix and geometric transfers | [GaussianPaths](GaussianPaths.md), [Diagonal](Diagonal.md), [PrimitiveOrbit](PrimitiveOrbit.md) | Obstructed by proved group and field restrictions | M |
| Rewriting four terms to three | [Refinement](Refinement.md), [Directed](Directed.md) | The final merge $1/a+1/b=1/c$ is (D) | D |
| Small auxiliary length or fixed cutoffs | [LengthMiss](LengthMiss.md), [TwoReturns](TwoReturns.md) | Refuted at specific primes; uniform lower bounds would be (D) | F, D |
| Decidability by finite automata | [PrimeAutomata](PrimeAutomata.md) | Concerns exact classification, not existence | — |
| Pell equations and units | (none) | Exponential size violates fact 2 | U |
| Structure that only primes have (cyclotomic splitting of $p$, Gauss sums modulo $p$) | [programs/B.md](../programs/B.md#december-14-2026--b2-first-milestone) | Below $10^7$ every non-square composite has a coprime hit from the same tests, so primality is not what makes them succeed (finite evidence) | Killed by B2 |
| Direct Beal transfer on $p+B^2=AC$ | [Family 385](../programs/C.md#december-15-2026--c3-testing-family-385) | Primitive terms have orders $(1,0,0)$. Rescaling to powers already gives Beal's common prime. The raw comparison cannot distinguish even the paired reduced forms. No powerful progression in the fixed-row window is forced by the two bounded failures and residual congruences alone. | C3 candidate killed |
| Rational points, ranks, Ш and $L$-functions of abelian varieties (OpenAI family 386: BSD rank, Tate–Shafarevich, elliptic RH, Tate conjecture); Brauer–Manin | [Literature, December 20](Literature.md#december-20--family-386-rational-points-and-the-brauermanin-obstruction) | The surface $4xyz=p(xy+yz+zx)$ has positive rational points for every $p$, so a rank or a point from a vanishing $L$-value leaves all of (D). Its Brauer–Manin obstruction is known ([Bright–Loughran](https://arxiv.org/abs/1908.02526)): one Hilbert-symbol sign, no obstruction. Frobenius-trace cancellation supplies averages and signs. The release's residue construction acts on a vanishing fraction of the conjugates of points of unbounded degree, at a prime it chooses, not on a rational divisor | D, U, S, A (rejected at the gate) |
