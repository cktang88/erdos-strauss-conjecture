# Review of the two-modulus argument

**Pass, with a stronger paper bound.** I replayed [TwoModuli.lean](../../ESC/TwoModuli.lean) at SHA-256 prefix `34f5c9a16d74`. All four public declarations use only the standard axioms. The [script](../../scripts/two_moduli.py) at `a9a8345c1cd1` reproduced all three rows of the [paper](../TwoModuli.md) at `39cb49e1d88e`. Its two signs use opposite residues only at $\ell$. At both auxiliary cofactors the condition uses the same $p$. Sets of successful cofactors are compared separately for each $\ell$, which prevents combining different factors into a spurious pair.

## Checks on the original bound

The parameterization $h=abd,r=a^2d$ works with repeated factors. The count takes a union over the smaller coordinate and $d$, so no extra factor of $M$ is needed. For the height argument, either large coordinate would force $\ell\ll m^4+1$. After excluding these cases, a numerator $X+y$ with $0<y<\ell/2$ that is a positive multiple of $\ell$ has $X>\ell/2$, so $X+y<2X$. This justifies the estimate for $dUV$ even when the other numerator is zero. The congruence $p\mid176dUV+44mw+w^2$ has a positive right side. The resulting cutoff $\ell\ll_C p^{3/2}$ gives the exponent restriction $3(1/2+\delta)/2<1$. Both the constant $C$ and exponent $\delta$ must be fixed before taking the density limit.

## Extension by a quadratic norm equation

Keeping the notation of the paper, the positive lower relative density conclusion holds in the following wider ranges.

* For $0\le\delta<1/3$, exclude **either sign** at every prime $\ell>11$ even without a cofactor condition.
* For $0\le\delta<1/2$, exclude every **actual lift** $m\ell\mid p+4r$. This excludes every successful pair in `lift_pair`, since one of its two witnesses is an actual lift.

These extensions are on paper. The argument below replaces the bound for very large labels. Let $P<p\le2P$ and restrict to $X<\ell\le2X$ with $X\ge4P$. Thus $\ell>2p$ and $X\ll P^2$. Suppose $\ell\mid p^2+44$ and $\ell\mid p+4\varepsilon r$ for $\varepsilon=\pm1$, with $m\le C\ell^\delta$. Set
$$
A=\frac{4a^2d+\varepsilon p}{\ell},\qquad
B=\frac{176b^2d-\varepsilon p}{\ell},\qquad
w=\frac{p^2+44}{\ell}.
$$
Both $A,B$ are integers. For $B$ use $(4a^2d)(4b^2d)=(m\ell+1)^2$ and $p^2\equiv-44\pmod\ell$. Both numerators exceed $-\ell$ and neither vanishes by parity. Thus $A,B\ge1$. Their defining identity is
$$
(A\ell-\varepsilon p)(B\ell+\varepsilon p)=44(m\ell+1)^2.
$$
Each factor on the left is at least half its uncorrected value. Hence $AB\ll m^2$ and $|A-B|\ll m^2$. Expanding,
$$
(AB-44m^2)\ell+\varepsilon(A-B)p=88m+w.
$$
Here $0<88m+w<p$ for large $P$ since $m\ll_C P^{2\delta}=o(P)$ and $w\le p/2+o(1)$. Thus
$$
0<|AB-44m^2|\ll m^2P/X.
$$
For each $m$ this leaves $O(m^2P/X)$ possible products, even when the bound is small since the central value is forbidden. In the actual case $\varepsilon=1$ and $m\ell\mid p+4r$ give $m\mid A$, hence just $O(mP/X)$ possible products. Each has $P^{o(1)}$ factorizations by the divisor bound.

**For a fixed triple $A,B,m$ there are at most $P^{o(1)}$ pairs $(\ell,p)$.** Put $\Delta=(A+B)^2-176m^2\ne0$ since 176 is not a square. Completing the square gives
$$
(\Delta\ell-176m)^2-\Delta\big(2\varepsilon p-(A-B)\ell\big)^2=176(A+B)^2.
$$
Write this as $x^2-\Delta y^2=N$. All parameters and unknowns are polynomially bounded in $P$. For fixed sign, $x,y$ determine $\ell,p$. A square $\Delta$ gives at most $2\tau(N)$ choices by integer factorization. Otherwise $x+y\sqrt\Delta$ is an algebraic integer in the quadratic field, allowing imprimitive $\Delta$. Its principal ideal in the full ring of integers has norm $N$. Unique factorization of ideals gives at most $\tau(N)$ ideals of this norm, since a rational prime of exponent $e$ allows at most $e+1$ allocations even when split. In the imaginary case there are at most six units. In the real case both conjugates are polynomially bounded and their product is $N\ge1$, so their absolute values are also bounded below by an inverse polynomial. Distinct generators of the same ideal with norm $N$ differ by norm-one units. In one embedding the absolute values of successive such generators, modulo sign, have ratios at least $(3+\sqrt5)/2$ because a nontrivial norm-one unit of absolute value greater than 1 has absolute integral trace at least 3. There are $O(\log P)$ possibilities per ideal, uniformly in the field. This proves the bound.

Summing over $m\le C(2X)^\delta$ now costs at most
$$
P^{1+o(1)}X^{3\delta-1}\quad\text{or, for actual lifts,}\quad
P^{1+o(1)}X^{2\delta-1}.
$$
Both give $o(P/\log P)$ over all large dyadic intervals in their respective ranges. From $\sqrt P$ through $4P$, the original label count with $\alpha=1/2+\delta<1$ gives $O_C((P^{(1+\alpha)/2}+P^\alpha)\log P)$, also sufficient.

## Density and its scope

With $L$ the set of prime labels defined in the paper, the relative density of avoiding all labels through a fixed $Y$ within any stated progression modulo 9240 is
$$
\prod_{\ell\in L,\ \ell\le Y}\left(1-\frac{2}{\ell-1}\right).
$$
Every label gives exactly two unit roots, and $\ell>11$ is prime to 9240. The product has positive limit since $\sum_{\ell\in L}1/\ell<\infty$ whenever $\delta<1/2$. For $Y<\ell\le\sqrt P$, apply Brun–Titchmarsh in the **original** progression with modulus $9240\ell$, losing a relative $O(\sum_{\ell\in L,\ell>Y}1/(\ell-1))$. The estimates above handle the rest. Taking $P$ to infinity before $Y$ gives the product as the relative density of avoiding either sign in the first range. In the second range the product is a lower bound for avoiding actual lifts. Their absence also has a relative density, since exclusions through any fixed $Y$ are finite unions of congruence conditions and the same tail vanishes. The dyadic estimates imply the corresponding cumulative statements by summing the intervals.

The ambient progression matters. The argument gives no lower density among primes already surviving other offsets or a norm miss, and says nothing about prime labels at or below 11.
