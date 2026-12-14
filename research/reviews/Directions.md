# Six construction reviews

December 13, 2026, Chicago. Each investigator checked live primary literature, related Lean projects and notebook listings before working. A different investigator reviewed each completed argument. These reviews concern the paper proofs and exact computations. Kernel results are identified separately in the [project state](../../STATE.md).

| Investigation | Independent reviewer | Check and disposition |
|---|---|---|
| [Change of marked denominator](../Pivot.md) | Directed splitting | Recomputed the nine allowed first choices at 2521 and every second move. Added the odd multiplier caveat and clarified that the first row is dispensable. |
| [Directed splitting](../Directed.md) | Change of marked denominator | Independent interval enumeration recovered 11 and 29 triples for 1201 and 3889 and first-round counts of 7 and 0. Specified exactly when further splits are forbidden. |
| [Auxiliary vector](../Auxiliary.md) | Vieta orbits | Checked both frames, the row exclusion and Hoffmann's Theorem 3.3(v). Removed a skip of multiples of the input prime from the norm-three test. The replay checks all 122 distinct denominators. |
| [Primitive weights](../PrimitiveOrbit.md) | Auxiliary vector | Checked the Euclidean step and gcd invariant, both reduced denominators and the progression of false positives. Recovered the 276 triples. The single odd prime criterion is conditional on all preliminary tests. |
| [Matrix group](../GaussianPaths.md#multiplying-the-forced-matrices-even-with-arbitrary-inverses) | Diagonal merge | Factored independently, recovering 41 triples, 195 candidates and 23 targets. Multiplied the words back out up to sign and checked both finite permutation actions. The exclusion concerns direct transfers. |
| [Diagonal merge](../Diagonal.md) | Matrix group | Verified the valuation, coprimality, parity and reciprocity arguments. Specified the range of the least denominator lemma. For an arbitrary orientation the discriminant can be negative. |

The two changes of numerator and the auxiliary vector produce solutions on different inputs. No argument here shows that they cover the remaining primes. The group exclusion and the Vieta counterexamples apply under the hypotheses in the notes. Neither supports a counterexample to Erdős–Straus.

**Additional review.** The Vieta investigator checked the interpretation of [MixedFrame.separation](../../ESC/MixedFrame.lean), in particular the restriction to the same $s,m,d$ and the exact product in the split obstruction. The frame investigator separately checked [the unordered-triple extension](../MixedFrame.md#a-comparison-for-the-whole-unordered-triple). The CRT sieve now specifies unit classes modulo $q^2$. This extension is on paper. For $225289$ the new script checks every admissible product at each of 133 denominators. A separate check using the conventional vector search in [auxiliary_frame.py](../../scripts/auxiliary_frame.py) also gave zero signed hits for lengths one through three.
