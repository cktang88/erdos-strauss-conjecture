# Divisor witnesses and the cost of a cutoff

**Checked outcome, December 11, 2026.** [TypeII.lean](../ESC/TypeII.lean) gives three equivalent tests at the residual primes. [SieveDepth.lean](../ESC/SieveDepth.lean) proves a simultaneous obstruction to two fixed cutoffs. The obstruction occurs even when both branches have solutions at the *same* smallest parameter pair. We still need to prove that one of the two branches always succeeds, or find a prime where both fail.

## The exact search

For an odd prime $p$, `ESC.sol_iff_sieve` is the equivalence between the positive integer equation and the following test. Seek positive $u,a,s$ and let $k$ be either $1$ (Type II) or $p$ (Type I). Require

$$s\mid ap+u,\qquad 4ua\mid s+k.$$

Set $v=(ap+u)/s$ and $d=(s+k)/(4ua)$. Then $4uadv=ap+u+kv$. In fact for **any** positive $n$ and $k\mid n$, replacing $p$ by $n$ gives the three denominators

$$duv,\qquad ndav,\qquad (n/k)dau.$$

This direction is `sol_of_sieve_divisor`. It accepts composite witnesses, including repeated prime factors.

For the converse, permute a solution so $x<p$, since three denominators at least $p$ contribute at most $3/p$. Write $y=gr$, $z=gt$ with $\gcd(r,t)=1$. The equation becomes $(4x-p)grt=px(r+t)$. The factors $4x-p$ and $px$ are coprime, as are $rt$ and $r+t$. Hence $4x-p\mid r+t$ and $rt\mid px$. If $p\nmid rt$ set $(u,v,k)=(r,t,1)$. Otherwise remove one factor of $p$ from $r$ or $t$ and reorder to get $uv\mid x$, $r+t=u+pv$, $k=p$. With $d=x/(uv)$ and $a=(r+t)/(4x-p)$, the desired divisor is $s=4uad-k>0$.

### A strict cutoff

When $p\equiv1\pmod4$, `sol_iff_shortSieve` permits the restrictions $s<p$ and $2ua<p$ simultaneously.

* In Type II the positive shift $4uvd-p$ is at least three. Thus $3a\le u+v$, and interchanging $u,v$ if needed gives $a<v$.
* In Type I interchange $a,v$. Equality would give $(4a^2d-1)u=2ap$. Since $4a^2d-1$ is coprime to $2a$, this forces a divisor of $p$ larger than one and congruent to three modulo four. Hence we can again take $a<v$.
* In either case $u(4avd-1)=ap+kv\le p(a+v)$ implies $u<p$. Therefore $sv=ap+u<pv$ and $4ua\le s+k<2p$.

### A sweep over one variable

Write $P=(p-1)/4$. For each $1\le h\le P$ let $s=4h-1$. By `sol_iff_dualSweep` it suffices, and is necessary, to find at least one hit in this table.

| Branch | Divisors to test | Hit condition |
|---|---|---|
| Type II | $r\mid h^2$ | $s\mid p+4r$ |
| Type I | $r\mid(P+h)^2$ | $s\mid p^2+4r$ |

For a linear witness, put $m=(s+k)/4=uad$ and $r=u^2d$. Then $r\mid m^2$ and $4ud(ap+u)=sp+kp+4r$. Conversely write $r=gu$ and $m=ga$ after extracting $g=\gcd(r,m)$. Since $r\mid m^2$ we get $u\mid g$. As $s$ is coprime to $k$, it is coprime to $4g$ and divides $ap+u$. This is `sol_of_square_modulus`. Type II has the useful feature that its divisor list is independent of $p$.

## Where bounded searches fail

`ESC.unbounded_sieve_parameters J N` constructs a prime $p>N$, $p\equiv1\pmod{840 J!}$, with **all** the following properties.

* It admits a solution. A single $q\mid p+1$ with $4\mid q+1$ and $4\mid q+p$ gives both types at $u=a=1$.
* In every Type II certificate $s>J$.
* In every Type I certificate $d=(s+p)/(4ua)>J$.

For Type II, $p\equiv1\pmod s$ would give $s\mid a+u$ despite $s\ge 4ua-1>a+u$. For Type I, $p\equiv1\pmod{4d}$ would give $s\equiv-1\pmod{4d}$. The Jacobi symbol $(d/s)$ then equals one by periodicity in the odd denominator modulo $4d$, using the representative $4d-1$ where $4d\equiv1$. Yet $s\mid p^2+4u^2d$, $s\equiv3\pmod4$, and $p\nmid s$ because $0<u<p$. Taking Jacobi symbols would make a nonnegative square equal to $-1$. These contradictions prove the two exclusions because every positive integer at most $J$ divides $J!$.

For actual solvable examples let $L=840J!$, $q=L-1$, $b=1+L(L-3)$. Then $b+1=q(L-2)$, so $b$ is coprime to $Lq$. Mathlib's Dirichlet theorem gives arbitrarily large primes $p\equiv b\pmod{Lq}$. They have exactly the required simultaneous congruences.

**Scope.** This is a qualitative obstruction to bounding the Type II modulus and the Type I coefficient together. The theorem does not bound the growth rate in $p$, force a large Type I modulus, or exclude a search over small $(u,a)$ with unrestricted factorization. A useful experiment would measure the least pair size among primes with both obstructions, keeping the two minima separate. For instance a pair-first search that factors $p+1$ immediately finds a witness on the whole progression just constructed.

## Sources and comparison

* [Elsholtz and Tao, §2](https://arxiv.org/abs/1107.1010) give the prime classification. [Dahan, Theorems 3.9 and 3.14](https://arxiv.org/abs/2608.24035v2) gives the two linear tests. [Dahan's code](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/tree/4f95205fcdc13e2dfe03601e460ffb5ef816584e) accompanies the search and sieve analysis. [Trybushnyi, Lemma 2.1, December 8 revision](https://arxiv.org/abs/2611.14167v2) uses the Type II identity for general fixed numerators. The exceptional-set estimate allows isolated exceptions.
* [Dahan, Theorems 2.1, 2.4 and 9.7(a), and Appendix A](https://arxiv.org/abs/2611.08717v1) supply quadratic duality, Jacobi obstructions and a quantitative Type II lower bound along a prime sequence. Here the paired square tests and the two different parameter exclusions are derived in one local notation. The formal argument for the latter constructs an explicitly solvable progression.
* [Murakami's December 9 paper](https://hexagonmath.org/2612.00878) and [Lean endpoint](https://github.com/planicrand/erdos-straus-depth-lean/blob/ec31050cd1741f8e2cd9e6aca1184473a6f22e6c/lean/quarter-range/V16Quarter.lean) give a stronger quantitative Type II avoidance result conditional on Dirichlet GRH. Our result has no GRH hypothesis. The large variable is $s$, distinct from the first-denominator offset.
* [Adeel-19U, Congruence.lean](https://github.com/Adeel-19U/erdos-straus-lean/blob/9d74577bf5fb81ad1e1a9e733e5376aff732df72/ErdosStraus/Congruence.lean) checks sufficient parametric congruences. [Math Discoveries, DefsAndBranches.lean](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean) works at prescribed shifts. [Kandukoori, Ramesh and Kumar](https://github.com/sushaan-k/erdos-straus-lean/tree/f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660) develop a fixed-numerator Type II classification and analytic sieve. [Wang's AI-assisted project](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) tracks barriers to analytic improvements. Those sources guided the choice of local targets. No external repository was imported or assumed correct.

Local Lean 4.36.0 checks of the named theorems reported only subsets of `propext`, `Classical.choice` and `Quot.sound`. The construction `sol_of_sieve_divisor` used only `propext`. No claim of publication priority is intended.
