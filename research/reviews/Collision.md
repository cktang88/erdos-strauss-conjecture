# Independent review of transfers from a Type I window

**Verdict, December 12, 2026 UTC.** I found no gap in [Collision.md](../Collision.md) at SHA-256 prefix `77ca2858b676`. The equivalence concerns the prescribed changed denominator $pK$ and a smaller input divisible by four. Its premise is success at that window. The two inequalities give necessary conditions for nontransfer, and the examples with injective residues at $944329$ permit Type II solutions elsewhere.

## Two independent conditions

By [the composite transfer test](../Composite.md), the additional requirement after finding opposite divisors is
$$
0<h<K,\qquad h\mid K^2,\qquad K=h+Ne .
$$
Given such an $h$, take $u=\gcd(h,K)$ and $v=K/(h/u)$. The divisibility $h/u\mid K$ follows prime by prime. Now $u,v\mid K$, $u<v$, and $uK=hv$ implies $u\equiv v\pmod e$. Conversely if $u<v$ are divisors congruent modulo $e$, take $h=uK/v$ and $N=(v-u)K/(ev)$. Then $h\mid K^2$ and $h\mid N^2e^2$. Since $\gcd(h,e)=1$, this gives $h\mid N^2$. Also $p-4N=(4h-1)/e>0$. This works independently of the choice of opposite pair.

For the counting formula, writing two divisors as $ma,mb$ with $\gcd(a,b)=1$ is equivalent to $mab\mid K$. Cancellation of $m$ is valid since $m\mid K$ and $\gcd(K,e)=1$. If residues are injective, each divisor has at most one opposite partner. The union of the support and its negative then has size $2\tau(K)-2A$. The complement map $d\mapsto K/d$ fixes the residue of $d$ precisely at $4d^2\equiv1\pmod e$. Injectivity there would require $K=d^2$. The relation $pe=(2d-1)(2d+1)$ then gives $2d+1\ge p$ and $e\ge p-2$. Under the strict bound, all $2^{\omega(e)}$ roots and hence their negatives are excluded. This proves both inequalities.

**Parity and sharpness.** Complementing both members of an unordered opposite pair is a fixed-point-free involution. A fixed pair would have product $K$ and give $4a^2\equiv-1\pmod e$, impossible at a prime factor $3\bmod4$ of $e$. Thus $A$ is even. Also every coprime opposite pair contributes at least two terms to the counting formula since its product cannot equal $K$. Hence $A=2$ forces a unique coprime pair with prime quotient $K/(ab)$. At $p=37,e=7,K=65$ the four residues $1,5,6,2$ are distinct with $A=2$. Both inequalities are equalities.

## Numerical checks

I ran the displayed example code and separately tested all 5,500 cases with $5\le p<500$ prime, $p\equiv1\pmod4$ and $3\le e\le500$, $e\equiv3\pmod4$. I compared collisions to divisors of $K^2$ below $K$ congruent to $K$, checking $0<4N<p$ and $h\mid N^2$ directly. Of 281 successful windows, 161 admitted a transfer. Both inequalities held whenever their hypotheses applied.

At $2521,27$ the only opposite pairs are $(17,91)$ and $(187,1001)$. All possible $(h,N)$ are $(7,630),(169,624),(1573,572)$. The last corresponds to $11\equiv119\pmod{27}$. The first opposite pair gives
$$
\frac4{2288}=\frac1{6188}+\frac1{4004}+\frac1{748},\qquad
\frac4{2521}=\frac1{42899857}+\frac1{4004}+\frac1{748}.
$$

At $944329$ the factorizations are $3^3\cdot283\cdot4789$ and $3\cdot13\cdot43\cdot113\cdot223$. I found the stated opposite pairs, no eligible $h$ in either square-divisor list, and negative signs for $4789,223$. I checked the exchange by enumerating $t\mid s,z\mid b$ for $t\equiv pz\pmod{4ua}$, and both Type II tests by products of divisors. Neither window passed these local tests.

I also checked both sparsity bounds directly across all 236,082 offsets. For support sizes $a=|D_t(x)|$ and $v=|D_t(px)|$ with $v>a$, I tested every exponent up to $\lfloor(v-1)/(v-a)\rfloor$. At the 14 offsets with $a=v$ I computed the multiplicative order $n$ of $p$ modulo $t$ by removing prime factors from $\varphi(t)$. A power equals $-1$ exactly when $n$ is even and $p^{n/2}\equiv-1\pmod t$. Neither bound failed. There were 64 successful offsets. The first was 47, where the fixed Type II test accepts $r=1444$ at $x=236094$. Neither Type II row succeeded earlier.

I refreshed arXiv, OpenAlex and GitHub and checked [Dahan's linear Type II condition](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex#L471-L500) and [Hughes's fixed-shift decomposition](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean#L401-L438). The extra same-residue requirement here comes from preserving two terms between inputs. These review checks are outside Lean.
