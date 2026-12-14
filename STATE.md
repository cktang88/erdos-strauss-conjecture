# Project state

**Open as of December 14, 2026, Chicago.** [Long-term program](PROGRAM.md) · [Ranked work queue](WORKQUEUE.md) · [Exact inverse test](research/Inverse.md) · [Literature and scan history](research/Literature.md) · [Reviews](research/reviews)

## Current result

**Where the remaining step stands.** [HardPrimes](research/HardPrimes.md) identifies the main observed cause of delayed Type II hits. At three hard primes, 52 of 62 delayed indices have $M+i$ built only from quadratic residues modulo $p$. A reciprocity lemma then rules out the second test at that index (paper, not in Lean). Burgess's bound limits this obstruction to about half of the QuickII range for large $p$ (paper, from the published theorem). The guaranteed inputs here have so far decided only such quadratic signs. Closing the gap requires forcing a divisor into one exact residue class for the given $p$. See the [December 14 decision](WORKQUEUE.md#reassessment-on-december-14).

**Neither proof nor counterexample.** The Lean reduction [RemainderPair.conjecture_iff](ESC/RemainderPair.lean) leaves one implication involving two Euclidean divisions. [Numerator.conjecture_iff](ESC/Numerator.lean) identifies the same gap as the existence of a larger representable numerator. A constructive proof of either implication would suffice.

### What a counterexample would force

**Checked in Lean.** [PairedNorm.conjecture_iff](ESC/PairedNorm.lean) gives this route from the original goal. [Details and finite controls](research/PairedNorm.md) · [Six independent reviews](research/reviews/Scale.md).

1. Reduce to a prime $p=4M+1$ satisfying ThirdResidual, including failure at offsets 3, 7 and 11. If QuickII succeeds we are done. Otherwise we need a Type I triple.
2. [PrimeSeed.supply](ESC/PrimeSeed.lean) produces a prime $d$ of negative character with $3d^2\le4pL$ and a root of $-pL$ modulo $d$ for every $0<L<p$. At $L=3$, [ScaledFrame.start](ESC/ScaledFrame.lean) constructs an entire progression of $b$ giving positive integral $s=(b^2+4d)/3$ and $W=(p+s)/(4d)$. If $a\mid W$ and $(ab)^2\equiv1\bmod s$, **finish** and **solve** give a triple.
3. If the construction at $(L,t)=(3,2)$ always fails at this $p$, all divisors of $K=3M+1$ equal 1 modulo 3. This follows already at $b=1$. The first offset test gives the same property for $X=M+1$. The two norm representations yield a determinant-two matrix and a split $M=i+j$ with $0<i\le j$ and $c^2=p+12ij$. **outside** proves every Type I common factor has a negative prime divisor outside $12ij(i+j)$.
4. **Open.** Under these simultaneous hypotheses, produce $s,a,d,A>0$ such that $p+s=4Aad$ and $s\mid4a^2d+1$. Equivalently supply [MixedFrame.At](ESC/MixedFrame.lean) for some $L$. The starting prime and square split are guaranteed. Their compatibility with the last division is unknown.

**Which directions survived?** [All unscaled lengths through five fail](research/LengthMiss.md) at 124138249. [The scaled rule](research/ScaledFrame.md) succeeds there and at 2457529 in Lean. On paper the same change can save an unbounded amount for a specified unordered triple. It still fails on whole inputs, including 9601 and 67369. The latter defeats 15 choices derived from both of its square splits. All of these primes have Type II solutions. No residual counterexample is known.

### Constructing a triple with independent signs

**Checked in Lean.** [MixedFrame.conjecture_iff](ESC/MixedFrame.lean) gives a top-down alternative to the Euclidean division route. Reduce to a prime satisfying ThirdResidual and failing QuickII. A [change of numerator](ESC/HalfPivot.lean) succeeds at $p+s=4X$ if $DR\mid X^2$ with $2D\equiv-1$ and $2R\equiv1\bmod s$. If both factors divide $X$ this would already give QuickII. Otherwise, or if no such pair exists, one may use the following construction.

1. Choose $s,a,b,L,A$ with $d=Ls-b^2>0$, $p+s=4Aad$ and $(2ab)^2\equiv1\bmod s$. Different prime powers may take different signs. **MixedFrame.solve** yields the triple $Aad,Avd,pavd$ with $v=(A+pa)/s$. **MixedFrame.redundant** excludes $b^2\mid AaL^2$ for $b,L>0$ when QuickII fails.
2. Try $L\le3$. If both short constructions fail, the exact remaining obligation is to supply such data for some $L>3$. Given Type I data, **of_tight** obtains an auxiliary length. An arbitrary input prime does not come with those data.
3. **MixedFrame.separation** gives arbitrarily large primes $p\equiv1\bmod m$ for every $m\ge2$, with an algebraic witness of length one. For the same $s,a,d$ either conventional sign needs $L\ge(4m+1)^2+1$. The specific product has no opposite-factor split. The [stronger comparison for the whole unordered triple](research/MixedFrame.md#a-comparison-for-the-whole-unordered-triple) is on paper and allows other triples at the same prime.
4. At $225289$, Lean verifies the successful mixed witness. The [finite check](scripts/mixed_frame.py) examines 133 distinct denominators across all 53 sorted triples and finds exactly one witness for $L\le3$, using different signs modulo 3 and 125. The [CRT start](research/MixedFrame.md#starting-with-a-prescribed-prime) can construct both signs from $p$ and arrange $4a\mid p+s$. Choosing the factors so that **$Ls-b^2$ divides $(p+s)/(4a)$** is open.

**Other reviewed findings.** [Directed.criterion](ESC/Directed.lean) characterizes when all terms supported on a common denominator split to equal leaves using forward moves alone. The [first shortening recurrence](research/Directed.md), [Vieta denominator obstruction](research/PrimitiveOrbit.md), [matrix group obstruction](research/GaussianPaths.md#multiplying-the-forced-matrices-even-with-arbitrary-inverses) and [quadratic splitting fields](research/Diagonal.md) are paper or computational results. See the [six independent reviews](research/reviews/Directions.md).

### Earlier direct constructions

1. [Refinement.complete](ESC/Refinement.lean) proves that a single reversible adjacent split generates all equalities of positive unit-fraction multisets. **Refinement.conjecture_iff** leaves the task of shortening four equal terms to three, with arbitrary intermediate lengths. The proof of connectivity is given both endpoints. The [binary construction](research/Refinement.md) on paper controls intermediate lengths.
2. [RatioTransfer.family](ESC/RatioTransfer.lean) constructs a starting triple for $3/p$ and a triple for $4/p$ whenever $p=12LABD-t>0$, $12L\equiv1\bmod t$ and $B^2D\equiv-4\bmod t$. [The example and progression](research/Thirds.md) include an escape at 322030801 and, on paper, infinitely many primes in the class 1 for any fixed modulus. Only the selected offset is shown to escape the specified lists of indices. **Choosing compatible inputs for each prescribed prime is open.**
3. Under full QuickII failure at a Mordell prime, [GaussianPaths.forced](ESC/GaussianPaths.lean) supplies three determinant-one integer matrices of squared norms $p+2,4p+2,16p+2$. Turning the matrices into successful transfers is open. The [control at 3361](research/GaussianPaths.md) defeats the proposed row and column reductions under the sum-of-squares conditions alone. The [geometric and orbit results](research/reviews/Natural.md) are paper arguments.

### Top-down proof obligations

1. Reduce to primes $p=4M+1$ with residue $1,121,169,289,361,529$ modulo 840 by the [Mordell reduction](ESC/InverseMordell.lean). This covers the ordinary conjecture and the strict variant for $n>2$.
2. Discharge [QuickII](research/Remaining.md). For $0<3i^2\le M$ check $4i-1\mid p+4r$ at $r\mid i^2$, or $4i-1\mid M+i+r$ at $r\mid(M+i)^2$. These two searches detect all Type II solutions here. Assume both fail at every index. No example of this premise is known to this project.
3. **Open.** Write $p=F_a a+r_a$ with $0\le r_a<a$, and similarly at $b$. Force a pair of positive integers with
   $$ c=ab-r_a b-r_b a>0,\qquad 4c\mid F_a+F_b+1 . $$
   [The checked proof](research/RemainderPair.md) sets $d=(F_a+F_b+1)/(4c)$ and gives denominators $dca,dcb,pdab$. Conversely a solution under step 2 supplies **TightI**, where the quotient and remainder equations force exactly this $c$. This converse assumes a solution. In a proof of existence the two indices must be supplied independently.
4. **Alternative construction.** Under the same exclusion it is equivalent to supply a prime $q\ge11$, $J(q,p)=-1$, for which $4q/p$ is a sum of three positive unit fractions. For any $A$ coprime to $p$ the [checked criterion](research/Numerator.md) for $A/p$ is $p+s=AW$, $D\mid W^2$, $s\mid p^2+AD$. One may even require $p\mid W$. The [unrestricted row theorem](ESC/FreeRow.lean) permits $q=p$ in the divisor test at $A=4q$, where it recovers step 2. The interpretation as a sum for $4q/p$ requires $q\ne p$.
5. **Alternative short construction.** [ReflectMark.conjecture_iff](research/ReflectMark.md) combines both branches in a short row $p+s=4qW$, $0<s<p$, for a prime $q$ of negative character. Seek $r\mid W^2$ with $s\mid4q^2r+p$ or $s\mid4qr+1$. The chosen prime may change during shortening. [JointRow](research/JointRow.md) gives a sufficient condition using factors of $W$ and the orders of their residues. The uniform supply of such factors is open.

### Alternative via a single long offset after step 2

1. **Choose the larger denominator.** [LongRemainder.conjecture_iff](ESC/LongRemainder.lean) reduces the full conjecture after FourthResidual, QuickII failure and Sparse to an integer $t>p$, $t\equiv3\bmod4$, with
   $$
   K=(p+t)/4,\qquad H=t-(pK\bmod t),\qquad H\mid K^2.
   $$
   At a fixed coprime offset in that range there is exactly one candidate for the divisor. The converse construction gives $K,(pK+H)/t,(pK+p^2K^2/H)/t$. To obtain a long offset **from an existing solution**, exchange the short pair and use $st=p^2+4u^2d>p^2$. This is the necessity direction only.
2. **Open selection step.** The offset can have either sign. For $(p,t)=1$, set $K'=\lceil pK/t\rceil$ and $L=\gcd(K,K')$. [On paper](research/LongRemainder.md#how-to-test-a-proposed-choice-of-offset) one needs $H/L\mid L$, equivalently $K+K'=mH$ with $m\equiv3\bmod4$. Seek a dependency across the intervals of constant $K'$ using the global Type II exclusion. Taking $t=p+2$ always gives $m=1$ and fails. At $N=K+K'$ fixed, changing the pair by $(1,-1)$ [cannot give two integral ratios](research/Neighbor.md) by the checked Vieta descent **Neighbor.separate**. A further test changes $N$. For odd $N$, any positive $H=4KK'-pN$ dividing $N$ already has $m=N/H\equiv7\bmod8$ since $4KK'=H(pm+1)$ and $KK'$ is even.
3. **A sufficient test at any offset.** For the distinct residues $D$ of divisors of $K$ modulo $t$, count $a\in D$ with $pa\in D$ and $a\in D$ with $-p^2a\in D$. [TwoReturns.force](ESC/TwoReturns.lean) constructs a completion if the counts sum to more than $\#D$. At 69001 and offset 87 the counts are 7 and 10 out of 16. The two earlier support inequalities allow a miss. The [examples](research/TwoReturns.md) have Type II elsewhere. No uniform lower bound on these two counts is known here.
4. **What failed.** The [six reviews](research/reviews/Quotients.md) cover the two calculations and the limits of single shared inputs, proper splits with bounded parameters, rational formulas and descent. The [nested inputs](research/NestedDivisors.md) show that infinitely many offsets can simultaneously miss both tests for a prescribed chain. This does not rule out a successful different input.

### The alternative using quadratic signs

1. **Use the same target in both tests.** [NegativeOffset.conjecture_iff](ESC/NegativeOffset.lean) is an exact alternative to steps 3–5. Put $\chi(a)=(a/p)$. Choose $p+t=4K$ with $\chi(t)=-1$. For $A=\{2d\bmod t:d\mid K,\ \chi(d)=1\}$ and $c=-p\bmod t$, [the paper calculation](research/NegativeOffset.md) gives Type II at $c\in AA$ and Type I at $c\in A/A$. Lean checks the equivalence for the remaining quotient problem as $t\mid x+py$ with **two individually positive-character divisors** $x,y$ of $K$.
2. **Open.** Use the absence of products to force a quotient on some negative row. A denominator $b\in A$ with $b^{-1}\in A$ cannot work, so seek $b\in A\setminus A^{-1}$ with $cb\in A$. The offset may exceed $p$. The two divisors may share a negative factor. The proof choosing the sign assumes a solution in the forward direction.
3. **What the tensor test established.** At $p=26209,42169$ and $t=19$, the product tensors agree up to a permutation of output labels preserving signs. Only the first gives a completion. The [integer tests](scripts/negative_offset.py) show that the actual target matters. Both primes have Type II elsewhere.
4. **An almost-all theorem, separate from the pointwise goal.** [MovingOffset](research/MovingOffset.md) prescribes one prime offset growing between the two logarithmic thresholds. Divisors of $K$ typically miss both targets while even the square of its radical gives all units. This holds with $o(X/(\log X)^{3/2})$ exceptions in the indicated split family. The [finite collision calculation and readout](ESC/Ternary.lean) are checked. The sieve and comparison are on paper. Full coverage implies Type II, so this method alone cannot settle step 2's exceptional case.
5. **Reassessment.** [Six investigations and cross-checks](research/reviews/Rethink.md) include an [obstruction to rational formulas](research/QuadraticMenus.md) in one positive-definite quadratic representation and a [counterexample to prime descent by scaling](research/ScaleSource.md). The next tests require actual factorization data and keep the residue labels. See the [ranked tests](WORKQUEUE.md).

### Earlier prime allocation for step 5

1. **Orient the pair.** [ReservePrime.sol_iff](ESC/ReservePrime.lean) is exact at a prime satisfying ThirdResidual and full QuickII failure. Of the two coordinates $a,b$ in $sb=ap+u$ and $p+s=4uad$, one has positive quadratic character and one negative. Swap them if needed. The positive coordinate $k$ and new offset $t$ can both exceed $p$.
2. **Choose a prime to leave outside the divisor.** [ReservePrime.conjecture_iff](ESC/ReservePrime.lean) gives the full goal after FourthResidual, QuickII failure and Sparse. For $0<u<p$, $k>0$, $(u,k)=1$, $(k/p)=1$, put $F=kp+u$, $N=4uk$. Require $N\nmid p-1$, $N\nmid p(k-1)+u$ and a prime $r$ with $(r/p)=-1$, $tr\mid F$, $N\mid t+p$. **Producing these data independently remains open.**
3. **Use both allocations.** [ReserveCover.force](ESC/ReserveCover.lean) proves a sufficient finite set criterion for two factors and complementary divisors. At 9601 six divisor residues and eight target residues in a set of size twelve force a solution. [Both character classes on paper](research/reviews/ReserveCover.md) give an exact test at a fixed pair of negative prime factors.
4. **A case with no divisor search left.** For $p\equiv9,25\bmod56$ and $F=14p+1$ or $p+14$ divisible by 27, [Reserve56.hit_iff](ESC/Reserve56.lean) proves that a divisor in either target class exists exactly when $F$ has a prime factor in [twelve classes](research/ReservePrime.md). [The review](research/reviews/Reserve56Lean.md) rules out weakening 27 to 9. The class table at 15 and [quadratic forms on a miss](research/ReservePrime.md#the-remaining-case-as-a-quadratic-form) are on paper. Use the primitive coordinates to seek a different row.
5. **Stop relying on the fixed seed.** [Independent enumeration](research/reviews/SeedSupply.md) at 8803369 rules out all products from both roots and both signs in the stated family, even allowing large offsets. QuickII succeeds at 107. The [two-gcd construction](ESC/SeedMatch.lean) at 21079081 and [trial repairs at 5 and 6](ESC/NormOrientation.lean) have Lean proofs but require additional inputs. See the [six investigations and their reviews](WORKQUEUE.md#latest-reviewed-decisions).

### Earlier norm construction for step 5

1. **The exact target under the exclusion.** The direct alternative would give a fixed Type II hit. It suffices and is necessary to find some prime nonresidue $q$ and a short row $p+s=4qW$, $0<s<p$ with $r\mid W^2$ and $s\mid4qr+1$.
2. **Supply checked in Lean.** [NormRotation.available](ESC/NormRotation.lean) takes a prime in any of the six classes and supplies a prime nonresidue $E<p$ and a primitive pair $E,U$ with $p\mid U^2+5E^2$. Each of $E,2E+3U,2E+U$ supplies a different prime nonresidue. The proof works for any initial prime nonresidue below $p$. The [signed extension](research/reviews/NormRotation.md) supplies seven on paper. These primes need not all have short rows.
3. **Row reduction checked in Lean.** Set $A=4q$, $pk+1=AC$ with $0<k<A$. [TwoResidues.row](ESC/TwoResidues.lean) reduces the fixed row to finding $d\mid W^2$, $0<d\le W$, congruent to $kW-C$ or $-pW\bmod s$. The second case uses $d=W^2/r$. The [paper transpose](research/NormRotation.md#transpose-a-whole-reciprocal-offset-on-paper) instead fixes the reciprocal offset $t=k+Aj$.
4. **Open supply of the divisor.** The proposed restriction to signed rotations of the least nonresidue is only sufficient. No argument yet forces any such label into either progression with the required divisibility. Prioritize the small complementary divisor and the relation between the norm quotient and the actual factorizations. See the [ranked tests](WORKQUEUE.md).
5. **Controls.** Lean rules out the least prime 19 in every short one-copy reflected row at 120121 and checks rotational replacements 23 and 37. At 1194769 Lean verifies three hits at the same rotated coordinate. [Independent enumeration](scripts/norm_rotation.py) rules out using only positive slopes at 3072001, and only the least reciprocal offset even with both signs at 21079081. These controls have Type II solutions. [Full scope and derivations](research/NormRotation.md).
6. **Why the priority changed.** [SignedShift](ESC/SignedShift.lean) and [SignStrategy](ESC/SignStrategy.lean) force a nontrivial multiplicative sign satisfying the specified positive relations to be the quadratic character below $p$. The [comparison on paper](research/SignStrategy.md) shows that adding arbitrary positive products to prescribed projective cells succeeds precisely when some selected pair is opposite. This limits the binary sign approach. A new identity producing the opposite pair would still be valuable.

### December 12 components applied to step 5

[Source-by-source review and decisions](research/December12Components.md) · [Lean review](research/reviews/ComponentsLean.md) · [Control checks](research/reviews/ComponentsControls.md)

1. **Exact target at a fixed norm.** Write $p+s=4K$ with $0<s<p$. [NormReroute.criterion](ESC/NormReroute.lean) produces a negative prime $h$ and the one-copy solution data at this very offset and $D=hv'$ exactly when $D\mid K^2$ and $s\mid p^2+4D$. Set $K=qW,D=qv$ for a trial multiplier $q$. The first test is now $v\mid qW^2$. The extracted $h$ may differ from $q$.
2. **A sufficient construction with one missing factor.** At a negative trial multiplier and $v=2,3$ (either value), the norm divisor already gives a hit on that row by [NormReroute.single](ESC/NormReroute.lean). The [sign argument](ESC/SmallComplement.lean) also handles $v=k\ell$, $\ell=2$ or $3$, $\ell\nmid qk$, $k\mid W^2$ and $(k/p)=1$. These are implications. No scale restriction on the trial multiplier has been proved sufficient.
3. **Two other sufficient constructions.** [PlacePacking](ESC/PlacePacking.lean) uses the prime valuations of pairwise products to force a diagonal square. [RadixPair](ESC/RadixPair.lean) handles the first factor of three and any subsequent ternary steps for actual divisor pairs. The needed compatible rows or spare factors are open supply problems.
4. **What the new tests exclude.** [The script](scripts/norm_reroute.py) checks all three reassignments at 2521 and a simultaneous miss for 106 restricted trial multipliers at 21079081. At the latter prime, the multiplier 657 with $v=3$ gives exactly the norm used by 73 with $v'=27$. Preserve the larger of the two parameters when restricting the other. The [height](research/ComponentsHeights.md) and [conditional GRH](research/ComponentsERH.md) arguments explain why abundance alone is insufficient. The automatic, several-row and ternary proofs in Lean are unconditional.

### Previous constructions and their limitations

1. **Exact alternative to step 3.** [DyadicSupport.conjecture_iff](ESC/DyadicSupport.lean) asks for positive $g,a,b$ with $4C(ga,gb)=g^2$, where $C(x,y)=xy-(p\bmod x)y-(p\bmod y)x$. A remainder match dilates by $g=4c$. Conversely even $0<4C(ga,gb)\mid g^2$ suffices for a solution. The [paper inverse](research/reviews/DyadicSupport.md) explains why scaling alone gives no new pair. The [strip lemma](research/DyadicSupport.md) gives a sufficient open interval. A fixed-sum path can skip it.
2. **Earlier sufficient target.** Fix the least positive quadratic nonresidue $N$. Use $4K=p+t$ with $0<t<p$ or $4K=pt+1$ with $t>0$. Keep divisors $a,b$ of $K$ that agree up to sign modulo $t$. Form a binary column from the prime exponent parities of $ab$, using common prime labels across rows. [ProjectiveTensor.force](ESC/ProjectiveTensor.lean) gives a solution from a product $Nu^2$ of such pairs. It suffices on paper to include known positive primes below $N$. This is a sufficient construction. Necessity for this prescribed $N$ is unproved.
3. **All columns at one prime.** [AllColumns](research/AllColumns.md) reduces even the unbounded reciprocal rows to finite parameters and verifies a three-offset certificate in Lean at $14401$. An [independent enumeration](research/reviews/AllColumns.md) confirms the 350 cells across 277 offsets. No two offsets generate 11. With smaller primes supplied, two work and one never does. The minimality proof uses Python. The example has Type II solutions.
4. **Which relations can matter.** The [two positive constructions](research/AllColumns.md#removing-prime-coordinates-without-picking-a-negative-orientation) eliminate every odd divisor of $p-1$ and additional divisors of $p-k$. A [gcd constraint adapted from the latest sieve paper](research/AllColumns.md#eliminating-private-primes-before-combining-rows) identifies coordinates that must cancel within one row. The [review](research/reviews/ProjectivePrune.md) checks the elimination independently. These are paper deductions and computations. They leave open how to force $N$ into the remaining span.
5. **Stopping rule.** [DualWindow](ESC/DualWindow.lean) gives exact character tests on both rows, removing the earlier six-class restriction at 31 for the full direct test. The [classification](research/reviews/DualWindow.md) and [second review](research/reviews/DualClassification.md) leave just eleven offsets for universal character coverage with the same cofactor on both rows. This limit is outside Lean and only concerns that criterion. Move to interactions of distinct offsets.

### Can a counterexample sign be ruled out?

* [ShortLink](ESC/ShortLink.lean) proves $2Q<3sN$ for a specific comparison involving $NQ$ and a smaller label. The [reviewed CRT construction](research/reviews/ShortAvoidance.md) defeats this strategy with prime $Q\ge N$ even through any prescribed reciprocal offset cutoff depending on $N$ alone. It can simultaneously suppress the dual tests through $N^{2-\delta}$. The ordinary tests remain uncontrolled. The CRT argument is on paper.
* [The restricted array](research/NeutralSpan.md) keeps all reciprocal comparisons and only direct equalities. These are the orientations available on the direct side under failure of QuickII. At 7257721 Lean checks a two-cell certificate for 37 using exactly these rules. At 8761 a [separating sign](research/reviews/NeutralSpan.md) proves the rule fails for 17 even with all smaller primes supplied. This computation covers **all** reciprocal offsets. Neither prime satisfies the full exclusion.
* **Reassessed.** The [large-coordinate argument](research/Augmented.md) eliminates sufficiently large prime shifts. The [unrestricted positive factors](research/reviews/FullExclusion.md) already generate all positive square classes. Return to this strategy only with arithmetic that supplies a negative product.

### Forcing results from the tensor investigation

1. [SharedLabel](ESC/SharedLabel.lean) assigns the same sign $J(x,p)$ to an integer across direct and reciprocal rows. Compare $xu,yv\mid K$ up to sign modulo the row modulus. Under failure this forces $J(y,p)=eJ(x,p)$ with $e=J(u,p)J(v,p)$. A negative product around a cycle, a change of determinant, or a nonzero mixed difference on a full face forces a solution. Lean verifies a three-modulus example at $2636929$.
2. For links from $x_i y_j z_k$ to 1, let $U$ count all links and $N$ count negative weights. On failure the entries of $N$ modulo two equal the entries of $U$ times a sum of three independent leg bits. [The arithmetic tensor application](research/SharedLabel.md) uses OpenAI's December planar two-error theorem to turn this identity into a sufficient test. With the [referee's interpolation](research/reviews/SharedLabel.md), a shared diagonal of size $m>2C$ in $N$ modulo two suffices if $U$ admits the stated lift of cost $C$. Only the arithmetic identity and elementary tests are checked here in Lean. The examples at moduli 255 and 4095 also have direct solutions.
3. **Missing construction.** Produce the required data for an arbitrary prime in step 2 of the main breakdown. The price comparison assumes an integer local restriction and an upper bound on the lift cost. Neither follows from the number of candidate labels. A search that chooses the signs by first finding opposite divisors does not advance this step.
4. [TensorHeight](research/TensorHeight.md) gives a separate Lean sufficient condition. In the signed gap matrix, a length-$n$ path through the retained candidates modulo $\ell^n$ forces one of their exact gaps to work. The [two-level Type II criterion](research/FareyPath.md) identifies the accompanying exclusions. [ForbiddenPair](research/ForbiddenPair.md) proves that neither index can divide $p-1$ when the gap is one.
5. [InverseCenter](research/InverseCenter.md) forces an opposite pair at offset 31 for $p\equiv9\bmod40$ as soon as $(31p+1)/40$ has any quadratic nonresidue divisor modulo 31. This is exact at that row. The density conclusions are on paper and do not apply pointwise.

### Decisions from the latest tests

* [MarkedSpectrum](research/MarkedSpectrum.md) at 3529 disproves extraction from the full asymptotic rate of a product mark even at a fixed gap. [AdelicPair](research/AdelicPair.md) shows how a cyclic permutation can fool arbitrarily many local tests on the same finite list. Keep the odd divisibilities on their original pairs.

* The [remainder experiment](research/RemainderPair.md) disproves choosing $a\le14,c\le2$ at all Mordell primes. It worked on every relevant entry of the pinned external list and failed at $991201$. At $2521$ even unbounded indices fail for $c=1$. Both examples have Type II solutions.
* [Least-prime certificates](research/LeastSupplier.md) rule out fixing either exponent alone without the exclusion. At $196081$ the least nonresidue 11 needs two copies, while at $2521$ it needs one. The combined least-prime rule and the [first two larger numerators](research/Numerator.md) remain unproved.
* [WordMove](research/WordMove.md) forces a solution on a family with seven specified factors. [CarryPrime](research/CarryPrime.md) excludes keeping the entire initial prime in the label. [PrimeSupply](research/PrimeSupply.md) gives a reviewed paper obstruction even with specified prime-power data. Prioritize a construction that uses the actual divisions of the same integer $p$.

### Ordered transfer underlying the short target

1. The standard problem and the strict version for $n>2$ reduce to the six [Mordell classes](ESC/InverseMordell.lean). At each such prime $p$, [Origins.conjecture_iff](ESC/Origins.lean) asks for a source at $p$ or a transfer from a smaller source. [Exchange.exact](ESC/Exchange.lean) replaces the first possibility by a second route from a smaller source. This latter equivalence holds at all primes $p\equiv1\bmod12$.
2. For positive $u,n,D$ put $s=4Dun-1<p$, $g=\gcd(s,u+n)$, $R=s/g$. There is always an explicit solution at the smaller odd nonsquare $R$ with ordered factors $u,n$. The first route succeeds if $s\mid u+pn$.
3. Otherwise require $4nD\mid p-1$, write $w=(p-1)/(4nD)$, and find $L\mid w+u$ and $A\mid L$ with $\gcd(L,w)=1$ and $s\mid u+nLA$. The same ordered factors yield a Type II solution at $N=LA$, then a Type I solution at $p$. Only $R$ must decrease. At $p=2521$, even the [least auxiliary input](research/reviews/Exchange.md) for $s=471$ is 3179. At $s=23$ it is 53.
4. **Open.** Force one ordered pair at a prime of interest. The induction hypothesis at $R$ supplies no information about a prescribed pair. The [local product theorem](research/LocalProduct.md) on paper exhibits compatible units with independent choices at every prime that miss all seven polynomial families. This obstruction leaves open how to use the factorization of $p-1$ and $w+u$ at an ordinary prime.

### Prior norm route

The following [offset formulation](ESC/Frontier.lean) is still useful for comparing the new reductions.

1. Assume [Core](ESC/Leaves.lean). The prime $p$ survives the first four offsets and the divisor-count filters, with neither a Type II nor a unit-family solution. We have no example satisfying these hypotheses.
2. A [short root](research/Leaves.md) has $d\ge11$, $J(d,p)=-1$, $a>1$, $2ad<p$, $t\equiv3\pmod4$, $t^2\le4da^2$ and $t\mid4da^2+1$. Assume no such root has $19\le t$ and $4da\mid p+t$.
3. Split into $p\equiv1,4\pmod5$. Only class 1 can use a reciprocal root below 19. Remove its [exact offset-11 pattern](research/SmallRoot.md), a prime factor in class 2 or 6 and a divisor in class 4 modulo 11 of $(11p+1)/4$.
4. **Open in each class.** Prove that some $t\equiv3\pmod4$ and $D$ satisfy the following, with $K=(pt+1)/4$.

$$
19\le t,\qquad 11t^2<p^2,\qquad 44(t+8)z^2<tp^2\text{ for every prime }z\mid K,
$$
$$
D\mid K^2,\qquad t^2<4D,\qquad D<K,\qquad t\mid4D+1.
$$

The saving 8 is [sharp](ESC/Seven.lean) under Mordell plus a primitive hit at $t\ge19$. The example at 218761 fails an earlier filter. The [referee's improvement to 11](research/reviews/Seven.md) uses the stronger hypotheses and remains on paper. The candidate [inverse rectangle](research/Dedekind.md) already satisfies the stronger Lean cutoff. Its count does not force the sum congruence.

**Second exact route.** After steps 1 and 2, keeping all reciprocal offsets, seek $d\ge11$ with Jacobi symbol $(d/p)=-1$ and $0<4du<p$ for which $p^2+4du^2$ has a divisor $s\equiv-p\bmod4du$. Its complement automatically has the same residue. [The norm proof](research/NormDivisor.md) decodes the pair and gives the reverse implication. The [prime-order criterion](ESC/NormGrowth.lean) uses bounded choices from disjoint allocations of factors. Under the [safe-prime hypotheses](research/SafePrime.md), the generated group is always large enough. Actual divisors can still miss. [ElevenBranch.miss_iff](ESC/ElevenBranch.lean) now identifies the exact [list of failures](research/ExceptionLists.md) at $d=11,u=1$ under Core and $J(11,p)=-1$.

### Where the norm proof stops

1. With Core and failure of First, [ElevenBranch.conjecture_iff](ESC/ElevenBranch.lean) leaves **Need 1** and **Need 4**. Both require a norm match. In class 1, remove the offset-11 reciprocal pattern. If $J(11,p)=-1$, class 4 is impossible. In class 1 the only remaining negative-11 cases have $-p\bmod44=27,31$ and fall in the [15 families](research/SafePrime.md). The other sign still needs a match in both classes.
2. In a listed family keep the actual factors of $(p^2+44)/15$. At target 27 the factor 89 forces [Type II](research/ElevenRescue.md), contradicting Core. This applies even when the residue table discarded 89. At 37 a second transfer uses $p\equiv2\bmod7$. The [finite bound](research/RootLimit.md) and independent enumerations show that 89 is the sole success for a common dual index with cofactors dividing 165 and both roots covered at a prime above 11.
3. For any admissible $d,u$ write $du=2^k n$, $n$ odd and $\ell=4\cdot2^k$. Collect the distinct classes $(s+p)/\ell\bmod n$ from divisors $s\mid p^2+4du^2$ with $\ell\mid s+p$ and $\gcd(s-p,n)=1$. [AllParity.exact](research/AllParity.md) proves that odd cardinality detects a match, even for composite moduli. **Open** in each remaining class is to force an admissible pair giving odd cardinality or rule out the simultaneous failures defining the input.

The alternative [two-prime target](ESC/Encounter.lean) keeps two negative prime occurrences from different parts of $K$. They may be equal. The [Schanuel comparison](research/Schanuel.md) shows how to distinguish the ordered pairs in a signed sum given algebraic independence of prime logarithms. Neither representation forces the first pair.

## Earlier exact criterion

There is also a [Lean equivalence](ESC/InverseMordell.lean) with two tests on primes in the six Mordell classes modulo 840. For each such $p=4M+1$, we need to prove that either the short Type II search passes or for some $0<2g<p$ the least positive inverse pair

$$
r=-p\bmod 4g,\qquad t=r^{-1}\bmod4g,\qquad c=(rt-1)/(4g)
$$

satisfies $c\mid g$ or admits a divisor $a=c+kz$ of $g$ with $k\ge1$, $z\in\{r,t\}$ and $11a\le g$. **The open step is to force at least one event at an arbitrary prime.** The pair exists for every eligible $g$. Its existence says nothing about divisibility. The [derivation](research/Inverse.md) gives explicit denominators.

## Strategy check

[GlobalMark](research/GlobalMark.md) gives a reviewed paper construction of a profinite input matching every quadratic character of an ordinary prime and the prime-power divisibilities of its predecessor, yet missing every primitive polynomial family. Lean verifies the finite second-moment steps only. The prime itself can be solvable. This rules out treating the compatible residues alone as sufficient. The actual factorizations of the linear rows remain available.

[Move](research/Move.md), [Reuse](research/Reuse.md) and [DoubleSign](research/DoubleSign.md) rule out simple ways to repair a failed mark while retaining a fixed prime, bounded replacement factors or just two signs. [ParityMove](research/ParityMove.md) proves a positive transfer from full coverage by a shared norm divisor, with that coverage still required.

The [second reading](research/OpenAIReview.md#shared-arithmetic-data) prompted the change of inputs. [Pasky's compression](research/LocalProduct.md) and [Dahan's formulas](research/reviews/Origins.md) are important prior work. The six parallel investigations and their separate reviews are [summarized in the queue](WORKQUEUE.md). We retired fixed menus, growing numerical ranges and a proof via the square class alone. [SplitPrime](research/SplitPrime.md) supplies a splitting prime unconditionally but also proves failure for the entire square class at 225289. The [two-modulus calculation](research/reviews/TwoModuliExtension.md) concerns initial progressions only. The [fixed-menu obstruction](research/FiniteEscape.md) assumes Schinzel H or, for the affine case, Dickson. These paper claims are separate from the Lean proof.

A count of available factors is insufficient. [Every 127 indices](research/Avoid.md) supply at least 27 distinct large negative primes, but 87,015 of 218,987 eligible rows in the [sample](research/Encounter.md) already violate the prime cutoff. [A second cutoff](ESC/DualFactor.lean) limits when a factor $z=4h-1\mid K$ can itself give a dual Type II hit at $h$ under the unit-family exclusion. It requires $12z\le(t-1)(t-9)$, with equality possible under the local assumptions. The [prime improvement and sharpness](research/reviews/DualFactor.md) beyond the local Lean result are paper arguments.

A spectral comparison of [unmarked tensors](research/Tensor.md) can lose the only relevant output. Keeping that target gives a stronger CRT test and a [digit lift](ESC/ThreeLift.lean). At 2636929 all 34 retained successful reciprocal rows evade [every tested subgroup](research/Cosets.md), including all 13 short hits. Both this prime and 134401 admit Type II at index five. The next priority is to use **the consequences of complete Type II failure across different rows**. Extending the same density or fixed-length tests is low priority. The [large-prime comparison](research/GIndex.md) now has a Lean restriction to five pairs, the window $t(t+23)<p$ and exclusion of base index zero at four small marks. It works inside one family. The [survey](research/Sweep.md) found a match on 479 of 1,732 inputs. The [unconditional](research/FreshBarrier.md) and [conditional](research/reviews/Switch.md) obstructions have different quantifiers.

## Alternative proof target

An alternative equivalent target is [`ESC.Pointwise`](ESC/PairBound.lean). For a prime $p=4M+1$ surviving the four initial offset exclusions, with no Type II solution and with the divisor-count restrictions in [Focus](ESC/Focus.lean), find positive $u,a,s$ satisfying

$$
\gcd(u,a)=1,\quad 22ua<p,\quad ua\nmid M,\quad
19\le s<p,\quad s\mid ap+u,\quad 4ua\mid s+p.
$$

`conjecture_iff_pointwise` proves both implications. **No argument yet forces a hit at every such prime.** No prime satisfying all the hypotheses has been exhibited here. A different route would be to exclude all remaining primes by proving Type II always succeeds.

## Top-down Lean map

| File | What it establishes |
|---|---|
| [SharedLabel](ESC/SharedLabel.lean) | Sign transfer in both rows, weighted cycles, determinants, the modular identity and a face test. |
| [TensorHeight](ESC/TensorHeight.lean), [MarkedSpectrum](ESC/MarkedSpectrum.lean), [AdelicPair](ESC/AdelicPair.lean) | A rank-two forcing criterion, limits of tensor powers and exact local divisibility. |
| [FareyPath](ESC/FareyPath.lean), [ForbiddenPair](ESC/ForbiddenPair.lean), [InverseCenter](ESC/InverseCenter.lean) | Two quotient levels for Type II, exclusions for determinant one and a solution criterion at 31. |
| [RemainderPair](ESC/RemainderPair.lean) and [Numerator](ESC/Numerator.lean) | Equivalent remaining implications after Type II failure. Both have explicit decoders. |
| [FreeRow](ESC/FreeRow.lean) and [ReflectMark](ESC/ReflectMark.lean) | Singular labels, the diagonal and the exact criterion for preserving a prime under reflection. |
| [WordMove](ESC/WordMove.lean), [JointRow](ESC/JointRow.lean), [CarryPrime](ESC/CarryPrime.lean), [PrimeSupply](ESC/PrimeSupply.lean) | Two sufficient conditions, an exclusion and the finite height lemmas for a paper obstruction. |
| [Statement](ESC/Statement.lean) and [Equivalence](ESC/Equivalence.lean) | The rational conjecture reduces to primes and is equivalent to the strict-denominator problem for $n>2$. |
| [Mordell](ESC/Mordell.lean), [Eleven](ESC/Eleven.lean), [Fifteen](ESC/Fifteen.lean) | Exact tests through offset 16. Outside the all-square case at 11 there are exactly two exceptional prime factors. At a Mordell prime, any success at 15 gives both types. |
| [Completion](ESC/Completion.lean), [Search](ESC/Search.lean), [AttackTree](ESC/AttackTree.lean) | Pointwise finite decision and exact divisor criteria. For $p=4M+1$ the progression search has at most $3M(\lfloor\log_2 M\rfloor+2)$ slots. |
| [Transfer](ESC/Transfer.lean) and [TwoShift](ESC/TwoShift.lean) | Two tests with $3i^2\le M$ detect all Type II solutions at residual primes. An equivalent third-row formulation trades two cutoffs against a factorization of $4pw+1$. |
| [Leaves](ESC/Leaves.lean), [Link](ESC/Link.lean), [DistinctRows](ESC/DistinctRows.lean) | Order the linked offsets, exclude equality and recover a solution from either shorter root test. |
| [Negative](ESC/Negative.lean), [SecondPrime](ESC/SecondPrime.lean), [SmallK](ESC/SmallK.lean) | Exact opposite factors with a negative prime. Separate cofactor primes over a short interval. Restrict the first four reciprocal rows. |
| [Unitary](ESC/Unitary.lean), [SmallRoot](ESC/SmallRoot.lean), [Encounter](ESC/Encounter.lean), [PrimeBound](ESC/PrimeBound.lean) | Exact opposite divisors, offset 11, two ordered negative prime occurrences and the equivalent short divisor target. |
| [Periods](ESC/Periods.lean), [Seven](ESC/Seven.lean), [Frontier](ESC/Frontier.lean) | Bound each prime factor using the gap between offsets. Feed the sharp Mordell cutoff into both open prime classes. |
| [Dedekind](ESC/Dedekind.lean), [NormDivisor](ESC/NormDivisor.lean) | From an inverse rectangle to a divisor, then an exact criterion with no order restriction. Analytic estimates stay outside Lean. |
| [Toggle](ESC/Toggle.lean), [NormGrowth](ESC/NormGrowth.lean) | Growth of independent product choices in prime-order groups. Realization by factors of one norm, with multiplicities enforced. |
| [NormEleven](ESC/NormEleven.lean), [ExceptionLists](ESC/ExceptionLists.lean), [ElevenBranch](ESC/ElevenBranch.lean) | Restrict the sign at 11, certify the exact failure lists for arbitrary multiplicities and split the outstanding universal implication. |
| [ElevenRescue](ESC/ElevenRescue.lean), [RootLimit](ESC/RootLimit.lean) | Use actual norm factors for Type II. Bound the one-modulus test by a small root or an exceptional product and eliminate that product at every cofactor dividing 165. |
| [NormParity](ESC/NormParity.lean), [AllParity](ESC/AllParity.lean) | Prime support parity, unit filter over arbitrary odd moduli, equivalence to the complete norm test. |
| [NormSwitch](ESC/NormSwitch.lean), [NormChain](ESC/NormChain.lean), [InverseSum](ESC/InverseSum.lean) | Exact translation retaining a divisor, restrictions on comparable targets and balanced determinant factors. |
| [LargeG](ESC/LargeG.lean), [GWindow](ESC/GWindow.lean), [GIndex](ESC/GIndex.lean) | Unique orientation for large factors, exact cofactor criterion and base-index exclusion. |
| [ArithmeticTensor](ESC/ArithmeticTensor.lean), [Heights](ESC/Heights.lean) | Marked-table obstruction and conditional two-form escape using an explicit abc hypothesis. |
| [Avoid](ESC/Avoid.lean), [DualFactor](ESC/DualFactor.lean) | Many distinct prime factors per block and a size restriction on transferring a reciprocal factor to its own Type II index. |
| [Mixing](ESC/Mixing.lean), [Tensor](ESC/Tensor.lean), [Fiber](ESC/Fiber.lean), [ThreeLift](ESC/ThreeLift.lean) | Character test, explicit loss of the tensor label, exact CRT intersection, sufficient capacity bound and iterative lift at 3. |
| [OpenAITransfer](ESC/OpenAITransfer.lean), [LogScore](ESC/LogScore.lean) | Conditional radical and Jacobsthal results and exact absence of cancellation for rational signed weights on ordered prime pairs under PrimeLogs. |
| [Crossing](ESC/Crossing.lean), [Union](ESC/Union.lean), [Change](ESC/Change.lean) | Conditional transfers using proper cofactors, a supplied prime at another index or a multiple of the initial modulus. |
| [Continuant](ESC/Continuant.lean), [PointwiseScan](ESC/PointwiseScan.lean) | Fixed-length numerator identities and finite-field constraints on amplification. The asymptotic obstructions are outside Lean. |
| [Inverse](ESC/Inverse.lean), [InverseMordell](ESC/InverseMordell.lean), [ComplementLift](ESC/ComplementLift.lean) | Exact alternative to Type II for all Mordell primes. A lifted divisor has a complementary test in a single residue class. |
| [Index](ESC/Index.lean) and [One](ESC/One.lean) | Upper $t$-steps give lower direct hits. At $c=1$ three bounded searches characterize the family $p=urt-u-r$ of Elsholtz and Tao. |
| [Coupled](ESC/Coupled.lean) and [GlobalII](ESC/GlobalII.lean) | A prescribed progression can ensure a hit in each run of 19 in a chosen interval. Negative prime factors of $p+4di^2$ are distinct for fixed $d$ in the proved range. Neither forces the desired congruences at every prime. |
| [Composite](ESC/Composite.lean), [Repair](ESC/Repair.lean), [Neighbors](ESC/Neighbors.lean) | Exact criteria for two retained terms at specified composite inputs, limits on repairing solutions from multiples, and a sufficient condition from adjacent multiples. |
| [Remaining](ESC/Remaining.lean), [Squarefree](ESC/Squarefree.lean), [Windows](ESC/Windows.lean), [Rank](ESC/Rank.lean) | The alternative target `Missing` asks for a squarefree nonresidue and two divisibilities. Four adjustable Type I searches are complete under $5p^3\le8SEB^2C$. Three searches suffice at fixed $d$. |
| [Saturation](ESC/Saturation.lean), [Rotation](ESC/Rotation.lean), [Linear](ESC/Linear.lean) | Failure limits the number and growth of divisor residues. Type II failure prevents exchanging divisors across a Type I factorization and permits a coprime normalization. |
| [Focus](ESC/Focus.lean), [Endpoints](ESC/Endpoints.lean), [PairBound](ESC/PairBound.lean) | The Type I test starts at 19. A bound $L$ for the first nonresidue gives $2Lua<p$, in particular $22ua<p$. [UnitSquare](ESC/UnitSquare.lean) gives $58ua<p$ on the unit-square branch modulo 892371480. |
| [FirstPair](ESC/FirstPair.lean), [FirstMiss](ESC/FirstMiss.lean), [FirstExchange](ESC/FirstExchange.lean), [Reverse](ESC/Reverse.lean) | At a first missing product $q=4j-1$, complete Type II failure excludes $(q,1)$ and leaves a proper divisor test at $(1,q)$. The explicit factorial progression always enters Type II. |
| [Split](ESC/Split.lean), [Remainder](ESC/Remainder.lean) | Exact split for $a(u+a)\mid M$. Two sufficient tests from dividing $M$ by $j$ recover solutions outside the exact-divisor search. |
| [Transport](ESC/Transport.lean), [Multipliers](ESC/Multipliers.lean), [Lift](ESC/Lift.lean), [Amplify](ESC/Amplify.lean) | Cross-pair moves and their limits, prime-cube obstruction, rigidity between prime inputs and exact duplication of scalable events. |
| [Blocks](ESC/Blocks.lean), [Adaptive](ESC/Adaptive.lean) | Character bound, removable factors and local residue exclusions. The analytic arguments in the [adaptive note](research/Adaptive.md) are outside Lean. |
| [Disproof test](ESC/AttackTree.lean) | A residual prime with `primeSearch p = false` is necessary and sufficient for a disproof. [Endpoints](ESC/Endpoints.lean) gives the equivalent exhaustive pair-search formulation. |

## Latest evidence and limits

* [Current scan](research/Literature.md#december-13-at-1107-am-chicago) and [new controls](research/NormRotation.md#falsification-tests-using-the-least-nonresidue). The signed candidate rule is unproved. The script tests three inputs separately from the kernel audit.

* The [2521 control](scripts/square_row.py) enumerates all short labels and their long reflections. Its [exhaustiveness argument](research/SquareRow.md#the-least-prime-cannot-always-be-reserved-twice) is on paper. At [281335321](scripts/move_mark.py) the changed-offset transfer attains the proved cost. Neither example is a counterexample to Erdős–Straus.

* [Scan below $10^9$](research/ElevenRescue.md) found 2,182 misses at $(11,1)$ among 6,693 eligible primes, 341 also failing at 19 and 23. Every miss had Type II by index 18. Each of the 15 families can survive 19 and 23, including one example above the scan limit. At [38523601](research/reviews/NormSwitch.md), $d=11$ misses for every positive $u$ coprime to $p$. This uses a Lean bound and an independent finite computation. Both $d=71,u=1$ and Type II work there.

* [Full prime search](scripts/decide_prime.py) returns explicit triples. [Independent tests](research/reviews/Decide.md) checked rational equality in both orders on all 22,044 primes below 250,000. The $O(p)$ word-operation and $O(\log p)$ storage bounds are paper arguments. The running time is exponential in input length. The Python program itself is outside Lean.
* [Inverse comparisons](research/reviews/Inverse.md) checked 83,720 lift progressions. Of the 11,250 four-offset survivors below $10^8$, 18 use a lift at their first hit. All also have direct hits at some $g\le10000$. The [unit-quotient analysis](research/One.md) uses Dickson's conjecture only for its obstruction to fixing a coordinate bound. No such assumption enters Lean.
* [The four misses](research/Blind.md) arose among 449,107 four-offset survivors below $8\cdot10^9$. These are computational exclusions of restricted searches. Lean positively checks both [neighboring](ESC/Neighbors.lean) and [direct](ESC/Inverse.lean) witnesses there. [The cofactor calculation](research/Cofactor.md) shows why simply carrying one divisor to a larger index repeats a known test.

* [First-product tests](research/FirstPair.md) distinguish 131041 and 241921 despite identical initial congruences and five offset failures. Both have Type II elsewhere. At 16267729, [direct enumeration](research/reviews/Complementary.md) rejects all 162 pairs with product dividing $M$. Lean checks a successful pair $(5,43)$ from $M=11\cdot369721+1$.
* [Independent numerical checks](research/reviews/Remainder.md) on primes below $10^8$ give 11,250 survivors through offset 15. The exact-divisor search hits 11,208. Using lower multiples of $j$ adds 38, then upper multiples add 4. This is a test of the proposed search only. Neither this count nor the search's universal success is a Lean theorem.
* In the [finite sample](research/Remaining.md), 2,681 primes below $10^7$ survive offsets 3, 7 and 11. Of these, [949 succeed at 15](research/Fifteen.md), leaving 1,732. All 2,681 pass the complete Type II test. Adding [the third row](research/TwoShift.md) lowers the first successful index at 2,240 inputs and lowers the sample maximum from 27 to 15. Factoring costs are excluded from this index comparison.
* At [102298249](research/reviews/Endpoints.md) all three Type II searches miss through index five. The coefficients 23, 37, 43 all fail and the fourth squarefree nonresidue 46 succeeds. Type II succeeds at six. At [944329](research/reviews/Focus.md) all the density and growth inequalities hold despite 64 successful offsets. These are computational tests, with separate reproductions.
* [The latest source checks](research/ClaimsUpdate.md) found no correction to the assumption in the Auro Zera file. Its [fixed search](research/reviews/Claims.md) fails at $165199609=12853^2$. [Examples](ESC/Examples.lean) verifies a strict solution there. [The G7 review](research/reviews/UnitSquare.md) distinguishes the unit squares from the other 2,723 excluded residues.
* [Barriers](ESC/Barriers.lean) constructs arbitrarily large solvable primes whose squares miss any given initial segment of offsets. Both inputs defeat the fixed search rectangle. This does not prove unbounded first offsets for prime inputs.

## Verification record

Lean 4.36.0 and pinned Mathlib. [The check script](scripts/check.sh) built the library, ran [Audit.lean](Audit.lean) over **4,064 theorem declarations across 174 local modules** including private and generated ones, and rechecked the numerical examples. Only `propext`, `Quot.sound` and `Classical.choice` were allowed. No GRH assumption was used.

With `--replay`, Lean's kernel and Nanoda accepted the exported central results and their transitive dependencies. Nanoda reported **78,752 declarations** with no errors. This count includes library dependencies. The export list is explicit in the script. It includes the top-down equivalences, the kernel table at 120121 and all public theorems of SeedMatch, NormOrientation, ReservePrime, ReserveCover, Reserve56, Ternary, NegativeOffset, LongRemainder, TwoReturns and Neighbor. It now also covers the central results of Refinement, Directed, RatioTransfer, HalfPivot, GaussianPaths, MixedFrame, PrimeSeed, ScaledFrame and PairedNorm. It does not certify the OpenAI preprint. The numerical theorem `SplitPrime.countertest` uses kernel reduction and is in the axiom audit, outside the separate replay list. The two checkers read the same completed export in parallel, with either failure propagated. The standalone audit also checks that the stated joint independence of $\pi$ and the prime logs implies the local PrimeLogs hypothesis. An earlier parallel whole-directory replay crashed and another checker could not read this toolchain's headers. The successful runs used `leanchecker --from-export` and `nanoda_bin`. Replaying an equivalence checks the reduction, leaving its open proposition to be proved.

Each of the six parallel lines of work received a separate [agent review](research/reviews). These are internal reviews. External projects are attributed individually, with inspection and local builds distinguished.

## Resume

Follow [AGENTS.md](AGENTS.md) and [PROGRAM.md](PROGRAM.md). They replace the open-ended procedure below.

Fetch the latest `main` and preserve local work. Compare new primary sources with the last scan before choosing tasks. For each proposed improvement identify the precise remaining implication and test its boundary cases. Keep separate reviews, run `scripts/check.sh` and use `scripts/check.sh --replay` after central changes. Update this state and the queue before pushing reviewed work.
