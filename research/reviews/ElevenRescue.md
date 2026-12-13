# Independent review of the Type II rescues

Reviewed [Lean](../../ESC/ElevenRescue.lean), [script](../../scripts/eleven_rescue.py) and [note](../ElevenRescue.md) at SHA-256 prefixes 8a0b34b15612, 31ef11cc201b and c2c94fe1e1ed. All nine public theorems recompiled. The mark equivalence used only propext. The other eight used only propext, Classical.choice and Quot.sound.

## Logical checks

The mark identity works for composite labels. For two roots, primality of $\ell$ licenses the step from a divisible product to one divisible factor. Coprimality with $m$ is used separately to lift to $m\ell$. Transfer can change the index. Only the conclusion at **some** short index is used. The same-index implication needs $h\mid M$ to transport the square divisor, which holds at both 5 and 6 here.

I independently searched the two-root range by computing both square roots of $-44$ modulo each prime $11<\ell<5000$ when they exist. For each $m\mid165$ with $m\ell=4h-1$, I enumerated divisors $r\mid h^2$ with $4r+P\equiv0\bmod m$, taking $P=46,61$ for the two CRT classes modulo 165. Only $\ell=89,m=55,P=61$ gave both roots via $r=81,93636$. The extra congruence modulo 11 matters even with a repeated 89. At $45354542521$ and $51781008241$ both primes reduce to 32 modulo 89 and both norms contain $89^2$. The first prime reduces to 2 modulo 11 and **no** divisor of $1224^2$ gives the dual congruence modulo 4895. The second reduces to 6 and exactly 81 works.

## Independent full count

I bypassed the prime-class presieve, starting with the six Mordell classes below $10^9$ and all five nonsquare classes modulo 11. I trial-divided the candidates for primality, factored $x=(p+t)/4$ and accumulated divisor classes of $x^2$ modulo $t$ by adjoining each prime factor twice. I excluded both forbidden residues for $t=3,7,11$ and just $4d+1\equiv0$ for $t=15$. The resulting 6,693 primes agree individually with the script. All have $p\equiv1\bmod5$ and target 27 or 31.

I factored the whole $p^2+44$, enumerated its divisors directly, and checked both Type II tests by enumerating divisors of the actual squares. The 2,182 norm misses, all family counts and least examples, and the full first-index histogram agree. Of the misses, 932 fail at 5, 733 at 6 and 341 at both. First hits split into 1,343 fixed alone, 3 dual alone and 836 both. The five label tests cover 73 distinct inputs. There were 568 with at least one neutral factor and 56 with two or more, with no repeated neutral prime. The pure 23 lists had lengths one and three with counts 351 and 12.

| Larger control | First index | Least dual divisor | Least fixed divisor |
|---:|---:|---:|---:|
| 138571025401 | 7 | — | 4961 |
| 45354542521 | 8 | 2 | 2 |
| 51781008241 | 7 | — | 3233 |
| 29132612401 | 7 | — | 17 |
| 41349956881 | 6 | — | 108 |

I verified primality, the early filters and the listed norm patterns on these five controls. The outside control 8803369 has target 19 and first fixed hit 121 at index 27. The finite counts and controls are computational evidence. The Lean proof gives sufficient conditions without guaranteeing one of these labels.
