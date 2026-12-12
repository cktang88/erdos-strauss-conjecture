# Two distinct positions for a negative prime

[Lean proofs](../ESC/DistinctRows.lean) · [Opposite pairs](../ESC/Negative.lean) · [Complete Type II test](Remaining.md)

Fix a prime $p$ in the six Mordell classes and a prime $q$ with $J(q,p)=-1$. In particular $q\ge11$ and $q\ne p$. Index the offsets and two rows by
$$
t_i=4i+3,\qquad X_i=\frac{p+t_i}4=\frac{p-1}4+1+i,\qquad
K_i=\frac{pt_i+1}4=\frac{3p+1}4+pi.
$$

**If the complete Type II test fails, every block $A\le i<A+q$ has exactly two marked positions for $q$.** One satisfies $q\mid X_i$ and the other $q\mid K_j$. Their offsets are mutual inverses modulo $4q$. Moreover, writing $h=|i-j|$,
$$
J(4h^2+1,q)\ge0.
$$
In particular if $J(5,q)=-1$ then they cannot be consecutive. These are divisibility statements across the full affine sequences. A position outside the cutoffs in [Negative.lean](../ESC/Negative.lean) need not be a candidate for those bounded tests.

## A collision already gives Type II

[Dahan, Diophantine coupling and elementary case](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3239-L3255) states the common-negative-prime obstruction and an explicit solution. Theorem `shared` verifies the conclusion directly for the two numerators, without assuming $\gcd(t,p)=1$, and records success of the repository's Type II test.

If $q\mid p+t$ and $q\mid pt+1$, subtracting the latter from $p(p+t)$ gives $q\mid(p-1)(p+1)$. Quadratic reciprocity gives $J(p,q)=J(q,p)=-1$. Thus $q\nmid p-1$, so $q\mid p+1$ and $J(-1,q)=-1$. Hence $q\equiv3\pmod4$. In [Linear.quick_of_divisor](../ESC/Linear.lean) take $u=a=1$ and $y=q$, since $q\mid p+1$ and $4\mid q+1$. This works for $M=(p-1)/4$ since $3\mid M$. Theorem `separate` applies the contrapositive to the two rows at the same offset.

## Period and separation

The slopes of $X$ and $K$ are 1 and $p$, both units modulo $q$. Each divisibility condition therefore picks exactly one index modulo $q$. Theorems `two_positions` and `unique_in_block` give the two distinct representatives and their uniqueness. By `offset_iff`, changing the index by a multiple of $q$ changes the offset by a multiple of $4q$ and conversely.

For **any** two marked indices, even without the failure assumption, one has $p+t_i\equiv pt_j+1\equiv0\pmod{4q}$. Subtract to obtain $t_it_j\equiv1\pmod{4q}$. Now
$$
(2(i+j)+3)^2=t_it_j+4h^2\equiv 1+4h^2\pmod{4q}.
$$
Theorems `product`, `gap` and `nonadjacent` check the resulting restriction. Zero is possible. At $p=1201,q=13$, the indices $i=11,j=7$ give $X_i=312$, $K_j=9308$, and $4h^2+1=65$. At the same $p$ with $q=11$, the two indices $7,6$ are adjacent. At $p=7561,q=19$ the two marks coincide at $i=9$, with $X_i=1900$ and $K_i=73720$, and indeed $19\mid7562$. These illustrate the individual claims, without any assumption that Type II fails at the example primes.

## Second negative factor

A further paper consequence is that in any block of $q^2$ indices, exactly $q-1$ positions satisfy $q\mid K_j$ and $q^2\nmid K_j$. Indeed the affine congruence has a single solution modulo $q^2$ as well. At each such position $J(K_j,p)=1$ from $4K_j=pt_j+1$. Thus $J(K_j/q,p)=-1$, so another negative prime $q'\ne q$ divides $K_j$. Under complete Type II failure neither prime divides $X_j$. The second prime can depend on $j$ and can repeat across different positions. Nothing here guarantees opposite divisors at any marked position.

I refreshed the primary Dahan source, the [Newton record](https://doi.org/10.5281/zenodo.23760689), [Pasky's sign transfers](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/Z62_INVERSE.md#L94-L105) and GitHub searches for Lean and nonresidue work on December 12, 2026 UTC. The common-factor result is explicitly present in Dahan. The statements here distinguish this overlap from the period, separation and exact branch checks.
