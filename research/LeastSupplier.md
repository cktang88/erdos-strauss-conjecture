# What a prescribed prime must divide

[Exact certificate](../scripts/least_supplier.py) · [Common row](SquareRow.md) · [Earlier denominator enumeration](Supply.md)

**The combined least-prime restriction remains open.** Each individual exponent can fail, even at the same least nonresidue $q=11$. At $p=196081$ all successful rows using that prime require the reflected branch and two copies. The single-copy problem is exactly a three-unit-fraction problem with numerator $4q$.

## Criterion for an arbitrary prescribed prime

Let $p>3$ be prime, $p\equiv1\bmod4$, and $q\ne p$ any prime. A witness consists of $X=qW$, $s=4X-p>0$, $\rho=q^e r$ with $r\mid W^2$, and either

* direct, $s<p$ and $s\mid4\rho+p$, or
* reflected, $s\mid4\rho+1$ at **any** length.

In a solution of $4/p$ exactly one or two denominators are divisible by $p$. This follows by clearing denominators, since divisibility of all three would give $4$ as a sum of three positive unit fractions. Denote by $D$ the unique denominator whose divisibility by $p$ differs from the other two, and by $g$ their three-way gcd. The following are equivalent existence criteria, on paper.

| Exponent allowed | Condition on some solution |
|---|---|
| 1 | $q\mid g$ |
| 2 | $q\mid D$ and either $q\nmid g$ or $q^2\mid D$ |
| 1 or 2 | $q\mid D$ |

These apply separately with $p\nmid D$ for direct and $p\mid D$ for reflected. In particular allowing one copy in either branch is equivalent to the existence of positive $x,y,z$ satisfying
$$
\frac{4q}{p}=\frac1x+\frac1y+\frac1z
$$
by scaling all three denominators. The character or leastness of $q$ plays no role in these equivalences.

### Proof

Use positive $a,b,c,d,m$ with $\gcd(a,b)=1$. The standard parametrizations from [Elsholtz–Tao](https://arxiv.org/abs/1107.1010) have the following form.

| Branch | $D$ | Other denominators | Equations |
|---|---|---|---|
| Direct | $abd$ | $pacd,pbcd$ | $4abd=p+m$, $a+b=mc$ |
| Reflected | $pabd$ | $acd,bcd$ | $4abd=pm+1$, $a+b=mc$ |

For completeness, take $a,b$ as the reduced ratio of the other denominators. In the direct case write them as $pha,phb$. Then $(4D-p)hab=D(a+b)$, so $ab\mid D$. Put $D=abd$, $m=4D-p$. Since $p\nmid D$ we have $\gcd(m,d)=1$ and $mh=d(a+b)$ gives $h=cd$. In the reflected case put $D=pU$ and write the other denominators as $ha,hb$. Then $(4U-1)hab=pU(a+b)$, so $p\mid4U-1$ and $ab\mid U$. Put $U=abd$ and $m=(4U-1)/p$. The same cancellation gives $h=cd$. In both cases $g=d$ by coprimality of $ab$ with $c$ and the divisibility pattern. Conversely the identities give the solutions by substitution. The direct range is automatic since $m\le a+b\le ab+1\le D+1$ implies $3D\le p+1$ and $D<p/2$.

Go from these parameters to rows by taking $\rho=a^2d$ and $X=aud$, where $u=b$ for direct and $u=c$ for reflected. In the direct case $s=m\mid X+\rho$ and in the reflected case $sm=4\rho+1$. In both, $\gcd(a,u)=1$. Interchanging $a,b$ gives the other orientation, possibly a long reflected row.

Conversely reduce $X/\rho=u/a$. Since $\rho\mid X^2$, we get $\rho=a^2d$, $X=aud$. In the direct case $\gcd(s,X)=1$ since $0<X<p$ and $s=4X-p$. Thus $s\mid X+\rho$ gives $s\mid a+u$. Set $b=u,m=s$. In the reflected case $m=(4\rho+1)/s$ gives
$$
pm+1=4da(um-a).
$$
Set $b=um-a>0$ and $c=u$. Since $m$ is coprime to $a$, so is $b$. The displayed parametrizations apply. In particular a long row causes no exception.

For a given orientation, removing $e$ copies requires $q\mid X$, $q^e\mid\rho$ and $\rho/q^e\mid(X/q)^2$. For $e=1$ this says $q$ divides both $a^2d$ and $u^2d$, exactly $q\mid d$. For $e=2$ it says $q\mid a$ or $q^2\mid d$. Allowing both orientations gives $q\mid ab$ or $q^2\mid d$ in the latter case, which yields the table.

## Exact obstructions

Run `python3 scripts/least_supplier.py` from the repository root, using only the standard library. The full sets of possible branches and exponents are

| $p$ | Least nonresidue $q$ | Direct | Reflected including long |
|---:|---:|:---:|:---:|
| 2521 | 11 | 1 | 1 |
| 120121 | 19 | 2 | 2 |
| 196081 | 11 | none | 2 |

At $196081$, $(W,r,s)=(4459,91,115)$ has $4\cdot11^2\cdot91+1=115\cdot383$. The decoded solution has $D=3681372931236$ and the other two denominators $49049,83633004$. Its common divisor is $91$. At $120121$ the same row $(1581,31,35)$ works with $e=2$ in both branches.

For independent checks the code uses the denominator product test for both numerators $A=4$ and $A=4q$. For a sorted triple $x\le y\le z$ one has $p/A<x\le3p/A<p$, $t=Ax-p>0$, $B=px$ and
$$
(ty-B)(tz-B)=B^2.
$$
The two factors are positive, so enumerate every divisor of $B^2$ up to $B$, check integrality and order and recover all triples. The factorization uses trial division of $x$ and the fresh prime $p$. This test excludes single-copy witnesses without using any bound on reflected labels. The script also checks short rows separately. A one-copy reflected witness always has a short orientation since $q\mid d$ persists under swapping and $a<b$ gives $p-s=(4da(b-a)-2)/m>0$. Equality $a=b$ would force $a=b=1$ and $m\mid2$, contrary to $m\equiv3\bmod4$.

### Implication for the next search

To refute the combined restriction one must exclude divisibility of $D$ in **every** solution. A failure of $q$ as a common divisor only excludes the first line. The distinction also separates this question from [Kastoris's distribution theorem for common divisors](https://doi.org/10.5281/zenodo.24695010), whose Type I realization result is asymptotic. [Prescribed nonresidue shifts](https://doi.org/10.5281/zenodo.24618671) and [Pasky's hard examples](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/data/z53/hcshifts/hard_primes_list.txt) target other restrictions. The live comparison also included [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [the Adeel Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [OpenAI Math PR 8](https://github.com/openai/math/pull/8), [the AI research archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) and [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952). No external code or unverified theorem is needed for the certificate.
