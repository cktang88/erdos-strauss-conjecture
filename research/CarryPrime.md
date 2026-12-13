# A forced prime can be unusable at every multiplier

[Lean](../ESC/CarryPrime.lean) · [Common row](SquareRow.md) · [Forced primes](GlobalII.md)

**Result.** Fix $q>0$, $p\ge4$, $p\equiv1\pmod4$, $\gcd(p,4q)=1$. At a one-copy hit
$$
p+s=4qW,\quad r\mid W^2,\quad
(s<p\text{ and }s\mid4qr+p)\quad\text{or}\quad s\mid4qr+1,
$$
neither $p+4q$ nor $p^2+4q$ divides $s$. This is **CarryPrime.neither**, including long reflected labels and arbitrary nonsquare $E=W^2/r$. At $p=1009$, $q=43$, both initial values $1181,1018253$ are prime. They have character $-1$ modulo $p$ because each reduces to $4q$. Thus **every** forced prime from both initial forms fails as part of the label, even after arbitrary changes of multiplier. The same $q$ works at $W=6,s=23,r=2,E=18$. The primalities, sign of 43 and witness are checked by **control**. All six theorems report only standard axioms.

## The transport calculation

Let $p+4q=cL$ with $c\le q$ and $\gcd(4q,L)=1$. If $s=aL$ then
$$
a+c=4qh,\qquad W+1=hL.
$$
Already $a\ge c$, excluding the short direct test. For a reflected hit write $4qr+1=bL$ with $a\mid b$. Since $a\ge3qh$, $b>h$. Now
$$
bW+(b-h)=4qhr,\qquad C=(b-h)^2/r\in\mathbb Z_{>0}.
$$
Integrality follows from $r\mid W^2$. Expanding gives $b\mid C+4qh^2$ and $CL<4qb$, the latter from $L(b-h)^2<b(bL-1)$. As $a\mid C+ch$, we get $C\ge a-ch\ge2qh$. Hence
$$
CL<4qb\le4q(C+4qh^2)\le C(4q+8qh),\qquad L<4q+2(a+c).
$$
This is **transport** and **cost**. Retaining a large factor with small cofactor forces a label at least quadratic in $L$ for fixed $q$.

Independently **long_bound** gives $2s<p^2$ for every one-copy reflected mark. Indeed $s\mid p^2+4qE$ by multiplying by the unit $4qr$. Both $4qr+1$ and $p^2+4qE$ are multiples of $s$ with quotients 3 modulo 4. If $2s\ge p^2$, then
$$
(3s-1)(3s-p^2)\le(4qr)(4qE)=(p+s)^2,
$$
giving $8s\le3p^2+2p+3<4p^2$. For $c=1$ the cost bound forces $p\le2a+1$, so $2s=2a(p+4q)>p^2$, impossible. The second initial value already exceeds the length bound.

## Even changing sides of the factorization fails, on paper

Suppose now $p$ is prime and $p\nmid s$, as in the [one-copy norm calculation](SquareRow.md#removing-one-copy-on-paper). Put $D=C(E)$, the least positive integer with $E\mid D^2$. For a reflected hit, write $st=p^2+4qE$. Since $4qD\mid s+p$, the complementary factor satisfies $t\equiv-p\pmod{4qD}$. Also $p\nmid t$ since $p\nmid W$. Thus $U=(p+t)/(4q)$ has $E\mid U^2$ and the same calculation makes $t$ a reflected label at $r'=U^2/E$. The exclusion applies to both factors.

For a direct hit write $sz=p+4qE$. Here $s\ge3$, $W<p/(2q)$ and $E\le W^2$, so $z<p^2+4q$. Suppose $z=bL$ with $L=p+4q$. Then $E=1+hL$ and $sb=1+4qh$. Thus
$$
E-s(b-h)=4qWh,\qquad E\mid(b-h)^2
$$
by squaring and using $\gcd(E,s)=1$. But $h<\sqrt E$ since $\sqrt E\le W<L$, and
$$
sLb=p+4qE\le(p+4qW)\sqrt E=(2p+s)\sqrt E<sL\sqrt E.
$$
Therefore $b=h$, which implies $b(s-4q)=1$, contrary to $s\equiv3\pmod4$. This excludes both initial primes anywhere in the successful new forms for the example above.

An additional finite check by trial division gives $p=146161\equiv1\pmod{840}$ with least nonresidue 13, where $146213$ and $21363037973$ are both prime. At this input $W=2811,s=11,r=877969,E=9$ gives a reflected hit. These examples do not exclude carrying proper factors of composite starting forms, starting from $i>1$, changing $q$ or using two copies. Neither assumes failure of all other branches.

## Source comparison

The December 12 Chicago refresh found [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) atop the exact ASCII arXiv query and [norm spectra](https://doi.org/10.5281/zenodo.24885065) in OpenAlex. Compared [Dahan's factor identity](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271), [Pasky](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [Adeel's Lean work](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). No external proof claim or code was used.
