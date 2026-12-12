# Independent review of the supplied-prime union

December 12, 2026 UTC. I checked [Union.lean](../../ESC/Union.lean), [union.cpp](../../scripts/union.cpp) and [Union.md](../Union.md) at SHA-256 prefixes `9fcf5b590c19`, `b547ec9830e6` and `a86356597412`. Lean reported only subsets of `propext`, `Classical.choice` and `Quot.sound` on the four public theorems.

**The stated cross-index criterion holds.** It assumes a successful divisor $z$ of the first form. The search over all denominators is broader. The finite coverage establishes no universal supply of qualifying denominators.

## Arithmetic and scope

On the six classes $p\equiv1\pmod4$. The least nonresidue $d$ is prime. The second prime nonresidue $L$ exists below $p$ because $p-d$ is a nonresidue coprime to $d$. Thus the range $2i<L$ implies $2i<p$. A negative prime $q\mid p+4dj^2$ cannot equal $d$ and therefore satisfies $q\ge L>i+j$.

Since $z\ge3$ and $4di^2\le(z+1)i<(z+1)p/2$, we have $0<zt<zp$. The positivity of $t$ follows from the input equality, while `coordinates` explicitly returns $t<p$. The equation $z+1=4dib$ gives $z(bt-i)=bp+i$, hence $V=bt-i>0$ and $p+t=4diV$. Substitution verifies the stated triple. All three terms contain $d$, so the [valuation criterion](../Ratio.md) allows this completion for $d$ exactly when $d^2\mid x$, or $d\mid iV$.

For $i\ne j$, a common $q$ would divide $4d(i-j)(i+j)$, impossible by the bounds and primality. Consequently
$$
q\mid x\iff q\mid V\iff q\mid bp+i\iff i\equiv4dbj^2\pmod q .
$$
If $V=qv$, the pair $i,v$ divides $px/q$ componentwise and $i+qv=bt$. Conversely `Target` includes $q\mid x$. The standalone positive implication `Target.complete` uses the divisors $u,qv$ of $px$. Its broader hypotheses require no character argument.

I enumerated each form's divisors in the three worked examples. At $67369$ the successful tuple $(i,z,b,V)=(8,607,1,111)$ uses $q=37$ from $j=2$. The smaller supplied prime 29 succeeds at a different denominator, consistent with the table. At $5881$ the only tuple is $(1,395,9,134)$ and none of the six supplied primes divides 134. At $3361$ there is no tuple.

The progression modulus is $840\cdot11\cdot43\cdot79=31388280$. The stated residue is coprime to it and equals $1,2,-1,-1$ modulo the respective factors. Consequently 11 and 79 are nonresidues by reciprocity, and $V=(p+1)/43$ contains 79 and excludes 11. I also checked $p=121157401$ in the progression. The infinitude claim uses Dirichlet on paper. The Lean theorem proves the target and resulting completion for prime inputs satisfying the progression.

## Code and replication

For $x=qm$, $p/4<x<p/2$ is equivalent to the integer bounds in `first` because $p$ is odd. Writing $D=p^k r$ with $r\mid m^2$ covers all divisors of $(pm)^2$ since $m<p$. Modulo $t=4x-p$ we have $p\equiv4x$, with both $p$ and $x$ units. Thus $D+px\equiv0$ becomes the three displayed tests by cancelling, respectively, $1,p,px$. The divisor generator holds the old list length constant for each new prime and appends all powers up to twice its valuation. It resets the list before reusing it for a different $m$.

For the stated bound $B\le2.2\cdot10^9$, $m\le B/22\le10^8$. The least-factor indices fit 32-bit unsigned storage. The two compiler conversion warnings with `-Wconversion` concern these bounded indices. The largest $4x^2+r\bmod t$ test, interpreted as $4x^2+(r\bmod t)$, is below $B^2+B<2^{64}$. The limit $d<L\le1000$ and $2i<L$ give $N_i<B+10^9$, and prime factors larger than the input are allowed. Modular exponentiation reduces its base before multiplication. Trial division by the precomputed prime list suffices for the input sieve because $B\ge10^4$ implies $B/22>\sqrt B$. An exhausted nonresidue list or excessive $L$ aborts the run.

I recompiled and ran the published scan with exclusive bound 2,200,000,000. It reproduced 3,358,062 inputs, 13 least-prime failures and zero union misses. Separately I sieved the six sequences $840k+\rho$ by crossing out $k\equiv-\rho/840\pmod\ell$ for primes $11\le\ell\le\sqrt B$, retaining the prime itself. This reproduced the input count.

For each of the 13 failures I recomputed $d,L$ by Euler's criterion modulo $p$ and regenerated the supplied prime set. At each tested $m$ I listed divisors of $m$ and their products with $p$, sorted their residues modulo $t$, and looked up $-qv$ for each residue $v$. This checks the original ratio definition. I exhausted all $m$ at $d$ and every smaller supplied candidate before finding the reported first $x$ at the reported $q$. All thirteen rows matched. The independent ratio computation was restricted to these thirteen inputs. The other inputs were covered by the published-code replay.

I refreshed [Dahan's source, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) and the records for [Liu](https://doi.org/10.5281/zenodo.24885066), [Newton](https://doi.org/10.5281/zenodo.23760689) and [Kastoris](https://doi.org/10.5281/zenodo.24695010) for context.
