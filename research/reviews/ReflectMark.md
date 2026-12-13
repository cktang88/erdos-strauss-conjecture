# Referee report on shortening with a prescribed prime

**Pass.** I replayed [ReflectMark.lean](../../ESC/ReflectMark.lean) at SHA-256 prefix `d8b555d72b7d`, checked the axioms for all 22 public theorems and read the [companion argument](../ReflectMark.md) at `d2a10c5d1a80`. Only `propext`, `Classical.choice` and `Quot.sound` occur.

## What the finite test preserves

The row formula forces $uad>M$, so natural subtraction loses no data. The reduced ratio $X/\rho=u/a$ recovers $a,u$ uniquely. The complementary entry $v=um-a$ is coprime to $u$ and to $a$, using $\gcd(a,m)=1$ for the latter. Equality would force $a=v=1$ and $m\mid2$, impossible. The exact identity
$$
m(p-s)=4da(v-a)-2
$$
therefore gives exactly one short orientation. The injectivity statement about $\rho$ also uses the separate uniqueness theorem for the index at fixed $M$.

With $q$ prime, one copy requires $q$ to divide both $a^2d$ and $u^2d$, exactly $q\mid d$. Two copies require $q\mid a$ or $q^2\mid d$ in this orientation. The short test accounts for the long orientation by adding $q\mid v$. This agrees with the independent [denominator criterion](../LeastSupplier.md) for the reflected type at prime $p$. The alternative $q\mid(pm+1)/4$ must retain the division by 4 for $q=2$. Normalizing an arbitrary opposite pair in `reciprocal_iff` preserves the entire product and hence the prescribed prime. The implication `supply` chooses a negative prime of $d$, potentially a different prime.

For the short target, $4qW\equiv p\bmod s$ and $s$ coprime to $4qW$ justify all cancellations. In particular multiplying the direct numerator by $4E$ gives $p(p+4E)$ modulo $s$, where $Er=W^2$. Multiplying the reflected numerator by $4qE$ gives $p^2+4qE$. These rewrites use the short coprime setting.

## Independent test of the missing orientation

At $p=2521$ I enumerated sorted denominator triples using the [product test](../../scripts/least_supplier.py), selected those with a unique multiple $D$ of $p$, factored every $D/p$ and checked the common gcd criterion. The sets of negative prime choices are exactly $\{11,19,29,47,53,163\}$ for one copy and $\{17,29,43,47,53,163\}$ for two copies, agreeing with the note.

A concrete warning about the quantifier is $q=43$ at this same prime. There is **no short witness in either branch at either exponent** with this $q$. I tested $15\le W\le29$ and every divisor of $W^2$. Nevertheless $W=38,r=19,s=4015$ works reflected at exponent 2, with quotient $35$. The associated triple is $(1026,1634,55610739)$. Its short coordinates are $(a,v,d,u,m)=(27,43,19,2,35)$, so the only reason the short representative passes the two-copy test is the $q\mid v$ clause. Switching to the negative prime $19$ gives a short one-copy witness $W=54,r=729,s=1583$. This example demonstrates why the prime can change in the final equivalence and says nothing against the conjecture.
