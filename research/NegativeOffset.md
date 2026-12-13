# One target, two operations

At a prime $p$ left by the [Mordell reduction](Mordell.md), set $\chi(a)=(a/p)$. Choose $t>0$ with
$$
p+t=4K,\qquad\chi(t)=-1 .
$$
Form a set in the units modulo $t$ and mark a single residue
$$
A=\{2d\bmod t:d\mid K,\ \chi(d)=1\},\qquad c=-p\bmod t .
$$

**For a fixed such row, Type II asks for $c\in AA$. Type I asks for $c\in A/A$.** The benefit of the negative sign is that the two tests now use exactly the same set and the same target. If the complete Type II search fails, we must find a row on which a quotient reaches the target that products miss.

[NegativeOffset.conjecture_iff](../ESC/NegativeOffset.lean) proves that finding the quotient at some negative offset is an **exact** remaining problem. It is stated without division, as $t\mid x+py$ for two divisors $x,y$ of $K$ with $\chi(x)=\chi(y)=1$. The product comparison and the tensor test below are on paper. This result does not establish the existence of the quotient.

## Why these are the two tests

Since $t$ is odd and prime to $p$, it is prime to $K$. Write $X=A/2$. As $\chi(K)=-1$, complementation pairs the positive divisors with the negative ones. Thus the residues of all divisors of $K$ form $X\cup K/X$. Every divisor of $K^2$ is a product of two divisors of $K$, so the support is
$$
XX\ \cup\ K(X/X)\ \cup\ K^2/(XX).
$$
For every $d\mid K$ the Jacobi sign $(d/t)$ equals $\chi(d)$. For odd prime factors this is reciprocity using $t\equiv-p\bmod 4d$ and $t\equiv3\bmod4$. For 2 dividing $K$ use $t\equiv-p\bmod8$. Therefore the first and last sets have positive sign at $t$, the middle set negative.

The Type II target $-K$ has positive sign. It belongs to the first or last set exactly when $-K\in XX$, hence $c\in AA$. The Type I target $-1/4$ has negative sign. Membership in the middle set means $-1/p\in X/X$, equivalent by inversion to $c\in A/A$.

These tests work even at long offsets. To see sufficiency directly, if $x,y\mid K$ and $t\mid x+py$ use the opposite divisors $x,py$ of $pK$. If $t\mid xy+K$ use $x,K/y$ since $y$ is a unit. The [two-fraction construction](../ESC/Mordell.lean) works without a size restriction. In this second case both remaining denominators are multiples of $p$, since the two offsets from $pK$ in the factorization can be taken as $pxy$ and $pK^2/(xy)$.

## Why a negative row suffices in the open case

Assume a solution and full QuickII failure. From the [short pair](../ESC/PairBound.lean) we have
$$
sb=ap+u,\qquad s+p=4uad,\qquad 0<u<p,\qquad 0<s<p.
$$
[ReservePrime](../ESC/ReservePrime.lean) gives $\chi(a)\chi(b)=-1$ and an exchange of $a,b$ preserving these equations with a possibly different offset. Choose the orientation with $\chi(a)=\chi(u)$ and call its offset $t$. Reducing $tb=ap+u$ modulo $p$ gives $\chi(t)=-1$. Thus $\chi(d)=-1$ as well.

If the two common signs are positive, take $x=u,y=a$. Otherwise take $x=ud,y=ad$. Either way they are individually positive-character divisors of $K=uad$ and $t\mid x+py$. They need not be coprime. At $p=2521$, Lean checks $t=205467$, $K=51997$ and $(x,y)=(319,4727)$ with common factor 29. Conversely the quotient supplies a solution directly. Only the forward argument uses the assumed solution.

The long orientation matters. At $p=4561$ start with $(s,u,a,d,b)=(63,1,68,17,4923)$. The exchange gives $t=330203$, itself a prime above $p$. Thus one cannot insist on a prime factor below $p$ in the offset of **this** orientation. The original $d$ still divides both denominators $K$ and is below $p/2$ by the short equation. In particular a small negative prime is available in $K$ for this construction, conditional on having begun with a solution.

## What a tensor of divisor products forgets

[Arithmetic tensor geometry, lines 175–213](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L175-L213) assigns an independent index shared over a planar set of points the half-perimeter of its convex hull times the logarithm of its dimension. A natural first attempt is to encode two independent prime factors $a,b$ of $K=ab$ by
$$
T_{a,b}=\sum_{0\le i,j\le 2}e_i\otimes e_j\otimes e_{a^i b^j\bmod t}.
$$
If the output map is injective, relabeling its image just gives two independent indices, each shared with the output. Any tensor functional invariant under invertible changes of the three bases gives the same value on every such example at the same positions and dimensions.

**Two real rows defeat this test.** Both primes are 169 modulo 840 and 8 modulo 19. Take $t=19$, so $c=11$ and $K\equiv2$ in both cases. The pairs of primes are in negative, positive order.

| $p$ | $K$ | $A$ | Divisor residues of $K^2$ |
|---:|---:|---|---|
| 26209 | $79\cdot83$ | $2,14$ | $1,2,3,4,6,7,9,11,14$ |
| 42169 | $53\cdot199$ | $2,18$ | $1,2,4,5,9,11,15,16,18$ |

Both product maps are injective. Matching outputs for each exponent pair preserves Jacobi signs and fixes $1,2,4$. It works for the binary restrictions at the same time. Neither row hits $-K=17$. Only the first hits $-1/4=14$. Indeed $2/14=11\bmod19$, while $11$ is not a quotient in the second row. Both inputs admit Type II at 11. This rules out inferring the prescribed hit from the unmarked tensor alone, even with the same two input signs. The argument leaves open constructions that tie the output basis to arithmetic.

At $p=1129$ the fixed class-number-one tests [all miss](reviews/Rethink.md). At $t=19$, $K=287=7\cdot41$ gives the first set $A$ again. Lean checks $x=1,y=7$. [Run the integer checks](../scripts/negative_offset.py).

## What to keep in the next construction

For each row retain the matrices on $A\times A$ given by
$$
R_{ab}=[ab=c],\qquad S_{ab}=[a=cb].
$$
The open case kills $R$. We need a nonzero entry of $S$ somewhere. A first necessary condition for a witness $a=cb$ is $b^{-1}\notin A$, since otherwise $ab^{-1}=c$ is a product. In fact the number of hits is exactly
$$
|A\cap c(A\setminus A^{-1})|
$$
when $R=0$. Removing the inversion-symmetric part from the second input is lossless. Summing over arbitrary targets discards the distinction again. The sums of the squared counts for products and quotients over all targets are equal by rearranging $ab=de$ into $a/d=e/b$.

A concrete test of shared indices should therefore keep the integer divisor $y$ that supplies $b=2y$. Two offsets using this divisor satisfy $4y\mid t-s$. For fixed $y$ write $t=4yj-p$. Then $x\mid yj$ is the remaining divisibility and $t\mid x+py$ is equivalent to $t\mid x+4y^2j$. Neither $j$ nor the residue $c$ is free across those equations. A successful argument must select an actual compatible pair with the quotient sign.
