# A single divisibility test at the larger denominator

## One variable left

[Lean proof](../ESC/LongRemainder.lean) · [Integer checks](../scripts/quotient_checks.py) · [Review](reviews/Quotients.md)

**Exact goal.** Under the residual assumptions and full QuickII failure it suffices and is necessary to find an integer $t>p$, $t\equiv3\bmod4$, such that
$$
K=(p+t)/4,\qquad H=t-(pK\bmod t),\qquad H\mid K^2 .
$$
There is no factorization in this test. The offset may have **either** quadratic sign. The main difficulty is selecting it. The fixed-row uniqueness theorem also applies to some smaller offsets, as described below. Neither fact gives a useful search bound compared with earlier methods.

For sufficiency $t\mid pK+H$ implies $t\mid p^2+4H$. The [numerator construction](../ESC/Numerator.lean) gives denominators
$$
K,\qquad K'=(pK+H)/t,\qquad Z=(pK+p^2K^2/H)/t .
$$
For necessity, take the [short pair](../ESC/PairBound.lean) with $sb=ap+u$, $s+p=4uad$ and $s<p$. Exchange the two coordinates to get $ta=bp+u$, $t+p=4ubd$. Multiplication gives
$$
st=p^2+4u^2d>p^2.
$$
So $t>p$. We have $p\nmid t$ since $0<u<p$, and $K=ubd$ is coprime to $t$. Now $D=u^2d$ divides $K^2$ and $t\mid pK+D$ by $ta=bp+u$. The single-candidate argument forces $D=H$.

Theorems **unique**, **test**, **solve**, **sol_iff** and **conjecture_iff** check this reasoning. For example $p=1201$, $t=63671$ has positive sign, $K=16218$, $H=5508$, $K'=306$ and $Z=1082101$. Keeping the negative-sign restriction from the other reduction during this exchange could discard the witness.

## How to test a proposed choice of offset

The following calculation is on paper. Suppose $t>p$, $t\equiv3\bmod4$, $(p,t)=1$ and $p\equiv1\bmod4$. Put $K'=\lceil pK/t\rceil$. Then $H=tK'-pK$ is coprime to $t$, and
$$
t(K+K')=4K^2+H,\qquad L=\gcd(K,K')=\gcd(K,H).
$$
Consequently $H\mid K^2$ is equivalent to each of the following tests.

* $H/L$ divides $L$. Indeed $\gcd(H,K^2)=H$ exactly when $H\mid\gcd(K,H)^2$, by comparing prime powers.
* $K+K'=mH$ for an integer $m\equiv3\bmod4$. In the forward direction cancel $H$ using $(H,t)=1$, and reduce $tm=4K^2/H+1$ modulo four. In the reverse direction use $4K^2=(tm-1)H$ and $4\mid tm-1$.

In particular $4KK'/(K+K')=p+1/m$ on a hit. Dropping the congruence would give a spurious construction at **every** $p\equiv1\bmod4$. Take $t=p+2$. Then $K=K'=(p+1)/2$ is odd, $H=2K$ and $m=1$.

The intervals of constant $K'$ are explicit. Put $s=4K'-p$. Then $st=p^2+4H$. In the coprime case $0<H<t$, so $p^2<st<p^2+4t$. On a hit $K'\le K$ and $m\ge3$ give $H\le 2K/3<t/3$, tightening the right side to $p^2+4t/3$. Within a fixed interval $H$ runs in steps of $s$ as $t$ increases in steps of four. Finding $H\mid (K')^2$ in one such interval is just the old divisor problem since $\gcd(K',H)=L$ when $p\nmid K'$. A selection argument still needs to use information across intervals or from the exclusion of Type II.

## Recovering the factors on a negative row

The following sign and multiplicity arguments are on paper. Keep the notation of [NegativeOffset](NegativeOffset.md). Let $p$ be a Mordell prime, $p+t=4K$, $t>0$ and $\chi(t)=-1$, where $\chi=(\cdot/p)$. In particular $(K,t)=1$. Write $H_0$ for the least positive residue of $-pK\bmod t$.

**Single candidate.** If $t(3t-1)\ge4K^2$, including every $t>p$, a positive-character quotient exists exactly when $H_0\mid K^2$. There is then just one primitive ratio. The common factor $d$ of the associated Type I denominators is determined by a gcd from the row. Every negative prime of $d$ can serve as the one-copy label of [ReflectMark](ReflectMark.md). No search over divisors or arithmetic independence assumption is needed to recover $d$.

## Decoding and multiplicity

For $x,y\mid K$ with $t\mid x+py$ reduce $x/y=u/a$ to lowest terms, so $K=uad$. Set $H=u^2d=Ku/a$. Then $H\mid K^2$ and $H\equiv-pK\bmod t$. Conversely for any positive $H$ meeting those two tests put
$$
L=\gcd(H,K),\qquad u=H/L,\quad a=K/L,\quad d=L^2/H .
$$
The last quantity is integral by $H\mid K^2$. These recover a coprime pair satisfying $t\mid u+pa$ since $L$ is a unit. Write $\rho=K^2/H=a^2d$. Then
$$
t\mid4\rho+1,\qquad m=(4\rho+1)/t\equiv3\bmod4,\qquad (3t-1)H\le4K^2.
$$
Indeed $t\mid4K^2+H$ and $H$ is a unit. The last inequality follows from $m\ge3$. Under the stated threshold $H\le t$, hence $H=H_0$ since it is a unit and $t\ge3$. For $t>p$ even $H<t/3$ by $mH=K+K'<2K<t$ below, using $K'<K$ from the orientation argument.

By sign transfer on divisors of $K^2$, $\chi(d)=\chi(\rho)=(\rho/t)=-1$. Thus $\chi(u)=\chi(a)$ because $\chi(K)=-1$. All positive-character pairs at this exact ratio are
$$
(x,y)=(hu,ha),\qquad h\mid d,\qquad\chi(h)=\chi(u).
$$
Exactly $\tau(d)/2$ integer pairs occur since $h\mapsto d/h$ flips the sign. This counts integer pairs before reduction modulo $t$. For $\chi(u)=1$ take $h=1$. Otherwise take any one negative prime of $d$. In this latter case no coprime positive pair represents the ratio.

Put $b=(pa+u)/t$. We have $a+b=um$ and $pm+1=4dab$. The second denominator $K'=ubd=(pK+H)/t$ has $(K,K')=ud=L$ where parentheses denote gcd, since $(a,b)=1$. Also $pK\equiv-H\bmod t$ gives $K'=\lceil pK/t\rceil$ in the single-candidate range. The two denominators have opposite signs, since $tb\equiv u\bmod p$ implies $\chi(b)=-\chi(u)$. Exactly one is below $p/2$ by the [orientation argument](ReflectMark.md). Hence $d<p/2$, and for $t>p$ the short denominator is $K'=ubd$ with $\chi(ub)=-1$. Therefore $d<p/(2N)$ for $N$ the least nonresidue. The negative prime of $d$ is below that threshold as well.

## Checks and scope

At $p=2521,t=205467$, $(K,H_0,L)=(51997,3509,319)$. This gives $(u,a,d)=(11,163,29)$. The only positive pair is $(319,4727)$ and 29 is compulsory. At $p=4561,t=330203$, $(K,H_0,L)=(83691,17,17)$ and $(u,a,d)=(1,4923,17)$. Here only the coprime pair works. At $p=8803369,t=513240435551$, $(K,H_0,L)=(128312309730,4510,4510)$, giving $d=4510$ directly.

Requiring a negative gcd even with free row choice fails at $p=1201$. Enumerating every short reflected representative by [ReflectMark](ReflectMark.md) gives the following tuples $(s,\rho,u,d)$.
~~~
(23,17,18,17)    (23,2754,1,34)    (31,1232,1,77)
(39,1550,1,62)   (71,53,6,53)      (339,13475,1,11)
(1043,18513,1,17)
~~~
For reproduction loop over $s=3,7,\ldots,p-2$, $X=(p+s)/4$, $\rho\mid X^2$ with $s\mid4\rho+1$. Then $g=\gcd(X,\rho)$, $u=X/g$, $d=g/(\rho/g)$. Every $u$ has positive sign and is preserved by exchanging the denominators. Also no prime divides all seven $d$. All these control primes admit Type II. The fixed-row obstruction at 2521 leaves open whether some coprime positive pair is always available after changing the row. Selecting a successful row remains open, as does an independent supply of the prescribed factor $d$ across rows.

## Sources

Direct revision checks included [Jiang on fixed denominator counts](https://arxiv.org/abs/2609.09204v2), [Trybushnyi on exceptional sets](https://arxiv.org/abs/2611.14167v2), [AI divisor work](https://github.com/RakTikoo/erdos-straus-certified-results/commit/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [Pasky](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Adeel's updated E7 work](https://github.com/Adeel-19U/erdos-straus-lean/commit/60029e42c19e11d5cec2a2b1011456d90c461233), [notebook solver](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and [OpenAI's release](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). These were relevance checks. Erdős 242 and OpenAlex returned 403 and 429. No external theorem is used.
