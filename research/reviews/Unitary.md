# Independent review of the reciprocal normalization

I reviewed [Unitary.lean](../../ESC/Unitary.lean) at SHA-256 prefix `c8db906a40eb` and its [derivation](../Unitary.md). **No gap found.** A separate build and `#print axioms` on all nine public theorems showed only subsets of `propext`, `Quot.sound`, and `Classical.choice`. In particular, neither primality of $t$ nor an external analytic theorem is assumed.

## Trying to break the normalization

The two starting conditions need separate arguments.

* If $xy\mid K$, cancellation of $g=\gcd(x,y)$ preserves $t\mid x/g+y/g$ because every factor of $K$ is coprime to $t$. The removed factor $g^2$ goes into the multiplier.
* If merely $x\mid K$ and $y\mid K$, the multiplier $K/(xy)$ need not be integral. Instead $a=x/g$ and $v=y/g$ are coprime and still divide $K$ individually. Thus $av\mid K$ and $d=K/(av)$ is an integer. The code uses this second argument in `of_divisors`.

For the fixed reciprocal index $t$, equality $a=v$ after normalization would force $a=v=1$ and $t\mid2$. This is impossible for $t\equiv3\pmod4$. The swapped ordering may change the partner $s$ and preserves $t$.

For an ordered pair the formulas $st=4da^2+1$ and $pt=4dav-1$ give $(p-s)t=4da(v-a)-2\ge2$. As $p+s=4dau$ with $u\ge1$, one has $2ad<p$. Character transfer uses $4d\mid p+s$ and $st=4da^2+1$, without assuming $d$ prime. For $a=1$ the unit exclusion applies. When $s=t$, a common negative prime forces Type II. When $s<t$, the constructed solution has offset $s$ and the fourth filter rules out $s\le16$. Because $s\equiv3\pmod4$, this gives $s\ge19$. Hence the failure of `First` leaves the order $t<s$. No reduction assumes that a prime satisfying all the hypotheses exists.

## Finite controls outside Lean

I enumerated all 27 primes up to 10,000 in the six Mordell classes. For each $t=3,7,\ldots,247$ I enumerated all pairs $x\le y$ of positive divisors of $K=(pt+1)/4$ with $t\mid x+y$. Among 1,546 pairs, 1,135 had $xy\nmid K$. All normalized correctly. After cancellation and ordering, 384 had $\gcd(a,K/a)>1$, showing that the distinction between $K$ and $K/d$ matters. The counts by order were 96 equal, 414 with $s<t$ and 1,036 with $t<s$. The equality and reverse cases are allowed in this sample because it has only the six-class filter.

* At $p=1009,t=15,K=3784$, the pair $(8,22)$ reduces to $(4,11)$ with $d=86,s=367$. Here $176\nmid3784$ and $\gcd(4,946)=2$. Requiring $a$ to be unitary in the full row would lose this witness.
* At $p=7681,t=47$, the pair $(2,327)$ has $d=138,s=47$. The prime 23 divides both affine numerators and has negative character. This illustrates the need to eliminate a diagonal before using the shorter bound.
* At $p=1201,t=159$, the pair $(4,155)$ gives $d=77,s=31$. The reciprocal index fails the shorter bound, and the fixed index succeeds. Dropping the failed-first-row hypothesis from the proof would invalidate its ordering step.

I also verified the cancellation at 12721 given in the note. The formal conclusion is an exact equivalence under the stated failures. It leaves the existence of an opposite pair open.
