# What unrestricted multipliers buy at v ≤ 3

**Paper result.** For prime p ≡ 1 mod 24, allowing arbitrary negative multipliers in [NormReroute.single](../ESC/NormReroute.lean) and the immediate v = 1 case gives exactly the [primitive Type I search](Pointwise.md) with u ≤ 3, before the extra exclusions. The bound 3 is necessary on some offsets even when the multiplier is completely free. Universal supply across offsets remains open.

## Normalization and an exact test

Fix 0 < s < p and 4K = p+s. Suppose qW = K, D = qv, v ∈ {1,2,3}, the character of q modulo p is −1 and s divides p²+4D. Then D divides K² by [single and criterion](../ESC/NormReroute.lean), immediately for v = 1. Set
$$
g=\gcd(K,D),\quad u=D/g,\quad a=K/g,\quad d=g/u .
$$
Since u and a are coprime and u divides ga², d is integral. In particular
$$
u=v/\gcd(v,W),\qquad K=dua,\qquad D=du^2.
$$
The minimum trial complement on this norm is u since any trial q divides g. Cancelling 4du modulo s gives
$$s\mid pa+u,\qquad 4ua\mid p+s.$$
Conversely take any such a,u positive and coprime with u ≤ 3. Set d = (p+s)/(4ua), q = du, W = a and v = u. Then s divides 4da²+1, hence also p²+4du². The [Type I sign](Remaining.md) gives character −1 for d and both 2 and 3 are squares modulo p. Thus q has the required sign.

For each u dividing K among 1,2,3 one need only test divisors a of K/u in the residue class −u/p modulo s. Equivalently at a reciprocal offset t ≡ 3 mod 4, ask for **coprime** divisors a < b of (pt+1)/4 with a+b a positive multiple of t at most 3t. Indeed b = (pa+u)/s > a gives a+b = ut and pt+1 = 4dab. Conversely set d = (pt+1)/(4ab), u = (a+b)/t and s = 4dua−p. Then st = 4da²+1 and (p−s)t = 4da(b−a)−2 > 0. These relations imply gcd(a,u) = 1 and sb = pa+u.

At [8803369](SeedSupply.md) the first short success in the v ≤ 3 trial family is s = 151 with (a,u,d) = (488,1,4510). I tested offsets 3,7,…,151 by the divisor rule. The separate QuickII search succeeds at s = 107. At 21079081, s = 3 already works with (41,1,128531). Thus neither example obstructs unrestricted supply. Under complete Type II exclusion one may skip every pair with ua dividing (p−1)/4 by [exchange](Linear.md).

## A row where 3 is essential

Take n ≥ 0 and
$$d=4987+590n,\qquad p=84d-59=418849+49560n.$$
Infinitely many p are prime by Dirichlet since the coefficients are coprime. They are 529 modulo 840. For all these primes take s = 59, K = 21d and D = 9d. Since d ≡ 31 modulo 59, K ≡ 2 and p ≡ 8, the norm congruence holds. Here gcd(K,D) = 3d, so u = 3 is necessary **on that norm**.

When d is prime too, all divisors of K² are exactly the 27 products
$$R=3^i7^j d^k,\qquad 0\le i,j,k\le2.$$
Modulo 59 none equals −K ≡ 57 and only (i,j,k) = (2,0,1) gives −p²/4 ≡ 43. Hence the fixed Type II test misses and the only eligible norm on this entire offset requires u = 3.

Further, if B = (7p+3)/118 = 24847+2940n is prime, the divisors of 7p+3 = 2·59·B have residues 1,2,5,10,34,50,59,67 modulo 84. Thus there is no [local Type II exchange](Linear.md) at (a,u) = (7,3). At n = 0 all three numbers p,d,B are prime. Infinitely many simultaneous primes would follow from Dickson's conjecture. Each form is primitive, the three are pairwise nonproportional, and at 2 and 3 the values at zero are units. At larger primes three linear forms forbid at most three residues. The unconditional example 418849 has other successful offsets, including 7.

## Search scope

The December 13 search included [arXiv by announcement](https://arxiv.org/search/?query=Erdos+Straus&searchtype=all&order=-announced_date_first), [Elsholtz–Tao](https://arxiv.org/abs/1107.1010v6), [Dahan](https://arxiv.org/abs/2611.08717), [recent Lean projects](https://github.com/search?q=erdos+straus+lean+sort%3Aupdated&type=repositories), [AI work](https://github.com/derekblair/math-proofs) and [notebooks](https://github.com/Tne-max/erdos-straus-solver). The revision API timed out and the problem page returned 403. No external code or unverified result is used to infer pointwise supply. The new calculation is outside Lean.
