# Review of HardPrimes

[Note](../HardPrimes.md) · [Script](../../scripts/hard_primes.py)

An independent agent refereed the note, the script and the December 14 sections of README, STATE and WORKQUEUE. It edited no files. All corrections below were applied before commit.

## Confirmed

* **Lemma.** Every step holds, including composite $q$. A common divisor of $x$ and $q$ divides $p$, so $\gcd(x,q)=1$. Since $(q-1)/2$ is odd, Jacobi reciprocity gives $(\ell/q)=(-q/\ell)=(p/\ell)=(\ell/p)$. All six classes are $1\bmod8$, so $M$ is even and an even $x$ forces $q\equiv7\pmod8$ with $(2/q)=1$. The splitting form holds for non-squarefree $q$ as well.
* **Prime $q$.** For prime $q\equiv3\pmod4$ the lemma's condition is exactly $-1\notin H$, since the unit group is cyclic of order twice an odd number. A separate sample gave equal counts, 3095 and 3095.
* **Burgess arithmetic.** With $r=2$ and $H\asymp p^{1/2}$ the bound is $p^{7/16}\log p=o(T)$, where $T=\lfloor\sqrt{M/3}\rfloor\approx\sqrt{p/12}$.
* **Reproduction.** The baseline, stress, signature and both calibration runs match the note exactly.
* **Brute force at 8803369.** Every divisor of $x^2$ was listed by trial division for $i\le27$. The second test fails at all 20 indices labeled R and at all 6 others, and the first test fails for $i\le26$. The hit at $i=27$ has $x=3^2\cdot11^2\cdot43\cdot47$. The labels agree with the script.

## Corrected before commit

1. The section heading said a *small* least nonresidue. It now says *large*.
2. The note cited a computational check of $(\ell/p)=(-q/\ell)$ that is not in the script. It now gives the reciprocity argument instead. The referee's own check found no mismatch on 43,669 odd factors.
3. "Two to four" odd prime factors at the non-R misses is now "two or three".
4. **Composite $q$.** There $-1\notin H$ is strictly larger than the lemma's condition. In one sample of 400 primes the lemma covered 3,482 composite cases and $-1\notin H$ covered 3,908. Of the 426 extra cases, 370 come from another odd Jacobi character $(\cdot/d)$ with $d\mid q$ and 56 from characters of higher order. Burgess controls only the lemma's condition. The note, WORKQUEUE and STATE now say so.
5. The step from "sign results are met on half the range" to "a further sign result cannot close the gap" is now marked as a heuristic.
6. The zero hits where $-1\notin H$ are forced by the definitions. They are now described as a check of the code, not as evidence.
7. Statements that Type II is delayed "exactly" by this obstruction are now restricted to the observed data: 52 of the 62 indices before the first hit at the three signature primes.
8. "Up to $10^{14}$" now names the three windows that were actually tested.
9. In the script, `signature` now rejects nonresidual input and handles a missing hit, and an unused variable is gone.
