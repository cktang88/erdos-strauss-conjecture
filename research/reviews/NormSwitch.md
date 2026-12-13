# Review of translating a norm

I checked [NormSwitch.lean](../../ESC/NormSwitch.lean), [norm_switch.py](../../scripts/norm_switch.py) and the [companion note](../NormSwitch.md) at SHA-256 prefixes `2ed19862e169`, `a984aaa213d2` and `adbfa7b34e1c`. I recompiled the module. All four theorems list only `propext`, `Classical.choice` and `Quot.sound`. The experiment reproduced and the conditional argument holds with the stated scope.

## Algebra and finite tests

Given $s\mid rw$, write $s=ab$ with $a\mid r$, $b\mid w$. Even if $r,w$ share factors, $rw/s=(r/a)(w/b)$. This allows taking the complementary target when $a^2>r$. For the example $(2521,11,4)$ the only targets are $471=3\cdot157$ and $13495=5\cdot2699$. Neither divides the reduced cofactor, so the second allocation really is necessary. In the proof of `short`, once $a<v$ the difference $pt-st=4da(v-a)-2$ is strictly positive. This step requires no upper bound on $4du$.

I reran the supplied script and independently regenerated the 68 misses using direct divisors and the sign test modulo 11. For $d=11$ I exchanged the loop variables. Let $A=(s+p)/(44u)$. Then
$$
p<44Au<2p,\qquad s=44Au-p,\qquad
s\mid p^2+44u^2\iff s\mid44A^2+1.
$$
The last step uses $p\equiv44Au\bmod s$ and $\gcd(s,44u)=1$. With $1<u<p/44$, the counts for retaining $1,3,5,15$ were $68,68,61,56$. For the allocation test I checked whether one factor of a complementary pair contains 15, or whether 3 and 5 can be put on opposite sides. This gave 10 first-only, 12 second-only, 34 both and 12 neither. Direct divisor enumeration at the alternative coefficients reproduced all twelve first $(d,s)$ answers.

For $P=38523601$ I verified primality by trial division, the norm factorization, the list $(3,5,5)$ and the stated early filters outside the survey's size bound. The independent loop below exhausted 13,328,550 pairs.

~~~python
P = 38523601
lo, hi = P//44 + 1, (2*P-1)//44
for A in range(1, hi+1):
    for u in range((lo+A-1)//A, hi//A+1):
        assert (44*A*A+1) % (44*A*u-P)
~~~

Here $hi=1751072<P$, so the required coprimality holds throughout. Larger indices coprime to $P$ cannot work by `short`. I also checked the witness $14915$ at $(71,1)$ and both Type II rescues with $r=5$ at index 5. This disproves a fixed-coefficient strategy on these initial filters. The finite enumeration remains outside Lean.

## Hypothesis H

The appeal to [Schinzel and Sierpiński](https://doi.org/10.4064/aa-4-3-185-208) requires a fixed finite family of irreducible positive-leading integer polynomials without a fixed prime divisor of their product. After identifying duplicates in $n=du^2$, the quadratics have distinct conjugate root pairs and negative discriminants. The five linear polynomials have distinct roots. The chosen $M$ exists because $P\nmid 4duF_n$ and $P\nmid tD_t$. At every prime dividing $M$, the polynomial values at zero are $P$ and copies of 1. At $P$ all denominators are invertible and $-4n$ is a nonresidue, so choosing $p\equiv1\bmod P$ works. At every remaining prime all leading coefficients are units and the prime exceeds the total degree. These checks also exclude nontrivial content.

For large simultaneous prime values each prime quotient adds only the identity residue modulo the relevant modulus, including when a fixed divisor and a quotient share factors. The denominator $D_t$ is divisible by 4, so the same reasoning applies after dividing $p+t$ by 4 and squaring. The sign is preserved modulo $4d$. The quadratic quotient itself bounds the radical below by $p^2/F_n$. This verifies the conditional statement without using GRH or a moving-form bound.

The initial filters here are the congruence, sign and early exclusions without the upper bound $10^7$. No conclusion follows for `Core`. In fact one may further require $19\mid M$, preserving all admissibility checks and ensuring $19\mid p+20$ for every constructed prime, which gives Type II at index 5. For $k\ge7$ the stated construction already includes 19 among the required small primes.
