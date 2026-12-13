# Review of the two-root support obstruction

**Pass.** I checked the [source of the gcd proposal](../December12Components.md#how-the-choice-of-trial-multiplier-changes-the-search), [earlier index 27 example](Squarefree.md), [completion identity](../../ESC/Completion.lean) and [short norm criterion](../../ESC/NormReroute.lean). The external search links in [SeedSupply](../SeedSupply.md) are background only. No external proof is needed for this obstruction.

All allowed primes differ from p, so s is a unit modulo p. With 4K = p+s, the two completion factors have p-adic valuations adding to exactly two. For valuations (1,1), the reduced factors R,D each satisfy 4R ≡ −p modulo s, and the quotients (4R+p)/s and (4D+p)/s are positive and 3 modulo 4. This rules out s > p. For valuations (2,0) the analogous quotients (4R+1)/s and (4D+p²)/s are at least 3 and 1 respectively. At s ≥ 2p² one would have
$$
(1+p/s)^2 \ge (3-1/s)(1-p^2/s) \ge 149/100,
$$
while the left side is at most 121/100. Thus the cutoff is valid even when K is far from the least denominator.

I independently recovered the least nonresidue 41, both roots using SymPy's modular square roots, all four factorizations and the distinct offset counts 358, 553 and 17003 by recursive enumeration of exponent vectors. For each of the 17003 offsets I enumerated divisors of K only, set A to their residues and tested that A ∪ pA is disjoint from its negatives by [atOffset_iff_opposite](../../ESC/Saturation.lean). All passed. The independent total of the divisor counts of K² was 1817841. The same support test and the separate dual divisor test both missed at every index through 26. At index 27, K = 2200869 is a multiple of 11 and 107 divides K+121.

For a divisor of one form, coprimality with E makes the gcd loss exactly gcd(3,s). In particular at s = 3, D = 1 the transformed congruence passes spuriously while p²+4D ≡ 2. For higher powers, dividing pn = 6E²+Bs by 3 before squaring is valid since n has valuation exactly one when 9 divides s. The two n values are 57549 and 7437366. The correction does not extend automatically to arbitrary mixtures of the two supports. These computations are outside Lean, and the example admits Type II.
