# Review of first products

**December 12, 2026 UTC.** I checked [FirstPair.lean](../../ESC/FirstPair.lean) and [FirstMiss.lean](../../ESC/FirstMiss.lean), SHA-256 prefixes `0cacc954b3f1` and `c37ef38ab89e`. Lean 4.36.0 reported only `propext`, `Classical.choice` and `Quot.sound` for `progression`, `first_product` and `miss_131041`. I found no gap in the statements. The positive construction **always gives Type II**. I wrote [FirstExchange.lean](../../ESC/FirstExchange.lean) to formalize this additional observation, so its independent review is separate.

## Which minimum?

I searched OpenAlex and GitHub for first products, witness minima and Type I results. [Dahan's Theorems 3.9 and 3.14](https://arxiv.org/abs/2608.24035v2), described in the [source repository](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/tree/4f95205fcdc13e2dfe03601e460ffb5ef816584e), use the two divisor classes for $ap+u$ modulo $4ua$. [Kastoris](https://doi.org/10.5281/zenodo.24695011) studies minimum denominator gcds. Here one orders the products $ua$ *after* excluding divisors of $M=(p-1)/4$, a restriction justified in the remaining problem by complete Type II failure. In the examples the restriction is part of the definition of `ShortPair`. A smaller product may supply an unrestricted Type I representation.

The least positive integer failing to divide $M$ must be a prime power. Otherwise its relatively prime prime-power factors are all smaller, so their product divides $M$. The theorem constructs examples for every prime $q>7$. It does not claim to cover all prime powers. In its explicit construction $q$ is itself a quadratic residue. Indeed $B=840(q-1)!\equiv-840\pmod q$ by Wilson. The choice $H=B$ gives $p\equiv1-H\equiv29^2\pmod q$. The exceptional choice $H=2B$ occurs only at $q=29$, where $p\equiv-1$ is again a square. Apply reciprocity since $p\equiv1\pmod4$. This last observation concerns the two explicit choices of $H$ in the proof.

## Checking the progression and the forced exchange

Write $s=H-1$, $R=1+H(q(H-2)-1)$. The identities $R+s=Hq(H-2)$ and $R+q=qs^2-s$ give the required divisibilities. The residue $R$ is 1 modulo $H$, $-s$ modulo $q$, and $-q$ modulo $s$. As $q$ is prime and $q\nmid s$, it is coprime to $Hqs$. Dirichlet applies without any assumption that these three factors are pairwise coprime. In the factorial construction $4m\mid H$ for every $1\le m<q$, whereas $q\nmid H$. Hence $m\mid M$ for every smaller $m$, and $4q\mid s+p$ gives $q\nmid M$. The threshold on $p$ ensures $s<p$ and $22q<p$.

A second calculation rules out using this family to test the full hypothesis. Since $4(q+1)=8((q+1)/2)\mid840(q-1)!$, put $v=(p+q)/s$. Reducing $sv=p+q$ modulo $H$ yields $v\equiv-(q+1)\pmod H$. Thus $z=v/(q+1)$ is integral and $z\equiv-1\pmod4$. Modulo $q$, cancellation of $s$ in $sv\equiv-s$ gives $z\equiv-1\pmod q$. Therefore $z\mid p+q$ and $4q\mid z+1$. This is the second linear class at exactly $(q,1)$, implying `QuickII` by [the transfer](../../ESC/Linear.lean). The lower bounds on the Type II modulus and Type I coefficient are compatible with this exchange. They are not exclusions of every Type II hit.

In addition, for any $q\equiv3\pmod4$ and $p\equiv1\pmod4$, the two conditions $s\mid p+q$ and $4q\mid s+p$ imply completion at offset $q$. The odd divisor $s$ divides $x=(p+q)/4$, and $s,p$ are opposite divisors of $px$ modulo $q$. Thus when $q=11$ the orientation $(11,1)$ already contradicts `ThirdResidual`.

## A missed first product

At $p=131041$, $M=32760=2^3\cdot3^2\cdot5\cdot7\cdot13$ has least nondivisor 11. The two orientations give

$$p+11=2^2\cdot3\cdot67\cdot163,\qquad 11p+1=2^2\cdot3\cdot120121.$$

I checked all divisors independently. None is $35\equiv-p\pmod{44}$. I also tested the two divisor alternatives at $x=32761,\ldots,32765$. All fail, and at $x=32766$ both Type II rows hit at index 6 with $r=9$. These checks agree with `miss_131041`. Enumerating positive coprime factor pairs of each $m\le44$ with $m\nmid M$ and divisors of $ap+u$ gives first success $(1,44,255)$ at $m=44$. Only the witness and the miss at 11 are claimed by the Lean example, not the minimality of 44. This example also fails the full no-Type-II hypothesis.
