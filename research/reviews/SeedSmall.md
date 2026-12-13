# Independent review of the unrestricted small trial

**Pass on paper.** I reviewed [SeedSmall](../SeedSmall.md) at SHA-256 prefix `f73934f47e53`. The equivalence is for short rows of primes $p\equiv1\pmod{24}$, with negative trial sign and $1\le v\le3$. No uniform existence result follows.

For $g=\gcd(K,D)$, $D\mid K^2$ gives $u\mid ga^2$ and coprimality gives $u\mid g$. Any competing trial on this norm has $q\mid g$. The candidate $q=g$ attains the lower bound $D/g$ because $g=du$, [typeI_sign](../../ESC/Remaining.lean#L71) gives negative sign for $d$, and $1,2,3$ all have positive sign here. Cancellation uses $\gcd(s,4K)=1$. In the divisor search retain $\gcd(a,u)=1$ for primitive output. A nonprimitive pair can be reduced by their common factor since it divides $K$ and is a unit modulo $s$.

The reciprocal conversion uses $s(a+b)=u(4da^2+1)$, so $t=(4da^2+1)/s$ is integral and $3\bmod4$. A common divisor of $a,b$ divides $u$ by $sb=pa+u$. Conversely the two coprime divisors give $ab\mid(pt+1)/4$, and $ut=a+b$ gives $\gcd(a,u)=1$. The displayed identities for $st$ and $(p-s)t$ force a positive short offset.

I independently enumerated divisors $q\mid K$ and trial values $1,2,3$ directly. At 8803369 there are no successes through offset 147. At 151 the only trials are $(2255,2),(4510,1)$, both normalizing to $(a,u,d)=(488,1,4510)$. At 21079081, $q=128531,v=1$ works at 3. At 418849 the sole trial at 59 is $(14961,3)$ even before filtering by character. At 7 the trial $(1277,1)$ works.

For the progression, $590$ is divisible by 59, $49560$ by 840 and $2940$ by 84. The residues of the factors in the two divisor checks are therefore constant whenever the required factors are prime. I verified the 27 products modulo 59 and eight residues modulo 84, primality of the three initial values and coprimality of each linear form's coefficients. Dirichlet applies to $p$ alone. The uniqueness assertion for the whole row additionally assumes $d$ prime. Infinitely many simultaneous prime triples remain conditional on Dickson.
