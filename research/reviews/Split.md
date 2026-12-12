# Review of the split criterion and the witness at 241921

**December 12, 2026 UTC.** I found no gap in the four public theorems in [Split.lean](../../ESC/Split.lean) or in `FirstPair.hit_241921` in [FirstMiss.lean](../../ESC/FirstMiss.lean). The reviewed SHA-256 prefixes were `78caa8eb0e63` and `29e2b4da252b`. All five checked with Lean 4.36.0 with only `propext`, `Classical.choice` and `Quot.sound`. I suggested the separate fixed-offset argument for $a=1$ during this review. That argument is outside the five declarations reviewed here.

## Scope and cancellation

Put $D=u+a$, $m=4ua$ and $T=1+4a^2k$. The extra assumption is $p-1=4aDk$, which gives $ap+u=DT$ and $p=T+mk$. If $s\mid DT$, distribute the prime powers of $s$ to write $s=et$ with $e\mid D$, $ty=T$. This does not need $D$ and $T$ to be coprime. Then

$$ s+p=t(e+y)+mk. $$

In the forward direction $m\mid s+p$ and $0<s<p$ prime to $p$ imply $\gcd(s,m)=1$. Cancellation of $t\mid s$ is legitimate. The reverse implication needs no cancellation. In `sufficient` the same equalities and positive $u,a$ give the required two divisibilities directly. There is no need for primality or a bound on the constructed divisor in that direction.

For positive $u,a$ one has $u+a+1<4ua$, so $y=1$ cannot give $m\mid e+y$. If $e=1$, the divisor $y$ gives Type II on the original linear form. If $t=1$, then $s\mid u+a$ and [the opposite-residue argument](../../ESC/Transport.lean) gives Type II. Thus `necessary` needs the failure of the **full** Type II search. It begins with a successful Type I witness at a pair satisfying the extra assumption. It does not assert the existence of such a pair.

## A canonical split and an additional exclusion

The following deductions follow directly from the identities above. For a fixed successful $s$ one may always take

$$ t=\gcd(s,T),\qquad e=s/t,\qquad y=T/t. $$

Indeed $e\mid Dy$ and $\gcd(e,y)=1$, whence $e\mid D$. Starting with any other split, divide $e,y$ by $g=\gcd(e,y)$ and multiply $t$ by $g$. Since $g\mid s$, cancelling $g$ preserves $m\mid e+y$. The result is precisely the canonical split. Therefore **any** split with $e\mid y$ gives a Type II witness $y/e$ at the original pair. Under complete Type II failure, the nontriviality conclusion applies also to the canonical split, with the extra condition $\gcd(e,y)=1$. In particular $s$ and $T$ share a nontrivial proper factor of both. Since $s$ is odd, $e$ must be an odd divisor of $u+a$ larger than one. A power of two for $u+a$ precludes this case entirely.

I tested this normalization by independent enumeration for primes $5\le p<10^4$ congruent to 1 modulo 4. I enumerated every positive pair with $a(u+a)\mid M=(p-1)/4$ by taking $a\mid M$ and $D\mid M/a$ with $D>a$. For each of 13,035 pairs I compared the set of positive $s<p$ dividing $ap+u$ with $m\mid s+p$ against all products $et<p$ from the split divisibilities. The sets agreed. There were 2,182 successful quadruples $(p,u,a,s)$ represented by 2,372 splits. All 2,182 canonical choices worked. Of these 1,369 had $e=1$, and 556 had all three entries greater than one. These finite counts do not impose the residual or Type II failure hypotheses.

## Examples

At $p=9601$ one has $M=2400$, $u=9$, $a=1$, $k=240$, $D=10$, $T=31^2$. The split $e=5,t=y=31$ gives $s=155$ and $s+p=36\cdot271$. The divisors of $9610$ have residues $1,2,5,10,11,14,17,22,25,26,31,34$ modulo 36. None is $-1$. The fixed Type II test still succeeds at $i=5$, $x=2405$, $r=65$, since $65\mid x^2$ and $19\mid2470$. The example concerns a single pair. Here 7 is the least positive nondivisor of $M$.

At $p=241921$ I checked primality by trial division. For $i=1,\ldots,5$ I enumerated the divisors of $(60480+i)^2$ and checked both branch tests. None succeeded. The same check at $i=6$ gives $r=4$ in the fixed Type II branch. The matching comparison prime $131041$ likewise misses the five offsets and succeeds at $i=6$ with $r=9$. The difference $110880$ is four times $\operatorname{lcm}(1,\ldots,11)$. For both quarter indices the least positive nondivisor is 11.

The successful orientation is $(u,a)=(1,11)$. Of the divisors of $11p+1=2^2\cdot3\cdot211\cdot1051$, only 211 gives $s+p\equiv0\pmod{44}$, and none is $-1\pmod{44}$. The quotient $(s+p)/44$ equals 5503. The orientation $(11,1)$ gives no Type I divisor. In the successful orientation $a(u+a)=132$ is divisible by 11, so it cannot divide $M$. **This example lies outside the split hypothesis.** It separates answers at product 11 with equal short residue data. Neither prime tests the implication conditional on complete Type II failure.

## Sources checked

The targeted arXiv and GitHub refresh included [Dahan's linear normalization and cofactor analysis](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L338-L354) and [Hughes's fixed-shift Lean criteria](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean). The split uses the specific additional divisibility $a(u+a)\mid M$ and an exact integer factorization of $ap+u$. No outside theorem is required to justify the cancellation.
