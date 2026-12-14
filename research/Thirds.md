# Changing three coordinates to escape a closed two-coordinate search

**Paper result.** [Pasky, §2](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/DESCENT.md) reports a closed pool of 133 denominators at $p=322030801$. Keeping any two entries from this pool and completing by two positive unit fractions never reaches a triple. We can escape from the four equal terms at the same prime in **two changes of three entries each**, followed by a merge. The second change comes from a modular identity on the ratio in a representation of $3/p$. This argument does not require the pool computation.

## A construction that also supplies the starting triple

[Lean proof](../ESC/RatioTransfer.lean) · [Forward search](../scripts/thirds.py) · [Reviews](reviews/Natural.md)

**RatioTransfer.family** works with positive $L,A,B,D,t$ satisfying
$$
12L\equiv1\bmod t,\qquad B^2D\equiv-4\bmod t.
$$
Put $p=12LABD-t>0$. No primality is needed. To make the input for $3/p$ set
$$
r=4LABD,\qquad a=4A,\qquad b=Bp,\qquad s=LD.
$$
Then $p+t=3r$, $pr=a b s$ and $a+b\equiv A(4+B^2D)\equiv0\bmod t$. With $g=s(a+b)/t$ this gives
$$
\frac3p=\frac1r+\frac1{ga}+\frac1{gb}.
$$
Change the ratio $4A:Bp$ to $A:3LBp$. Their sum stays zero modulo $t$ because multiplication by $3L$ inverts 4. With $k=3LABD$ and $h=D(A+3LBp)/t$ the result is
$$
\boxed{\displaystyle \frac4p=\frac1k+\frac1{hA}+\frac1{3hLBp}}.
$$
This constructs a family. It does not show that an arbitrary prescribed prime occurs. In the earlier Type I coordinates it takes $u=A$, $a=3LB$, $d=D$ and offset $t$. No priority claim is made for the family of identities.

**How far can the family go?** This paper corollary uses Dirichlet's theorem. Fix any positive $m$ divisible by 840 and choose a prime $q>60m+1$. Set
$$
t=12mq-1,\qquad L=13mq-1,\qquad B=1,\qquad D=t-4,\qquad A=m(qv+1).
$$
Then $12L=13t+1$. The progression
$$
p=(13t+1)(t-4)m(qv+1)-t
$$
contains infinitely many primes $p\equiv1\bmod m$. Its constant term is prime to $(13t+1)(t-4)$ since $t$ is odd, is 1 modulo $m$, and is $1+60m$ modulo $q$. For those primes $q$ divides $j=(t+1)/4$ but does not divide $M=(p-1)/4$. Thus this chosen $j$ lies outside **every** list $j\mid M^b$ for $b>0$. Other solutions at the same prime might be on such lists. Full QuickII failure is not asserted.

## What Lean checks

**RatioTransfer.read** constructs a triple from the ratio data. **RatioTransfer.move** and **solve** allow a general change $\alpha\to\beta$ with $\alpha r=\beta k=p+t$ and $\beta F\mid\alpha Es$. The argument below for recovering those data from a supplied triple is on paper. **escape** specializes the generated family to $322030801$ by taking $(L,A,B,D,t)=(3,33503,3,89,35)$.

## The rule

Start with $4/p=1/p+1/r+1/u+1/v$ by replacing three equal terms with a positive solution of $3/p$. Suppose $4\mid r$, $t=3r-p>0$ and $\gcd(t,pr)=1$. Put $k=3r/4$. Write $u:v=a:b$ in lowest terms. Then $t\mid a+b$ and $ab\mid pr$. Indeed $u=ga,v=gb$ give $t g ab=pr(a+b)$ and $\gcd(ab,a+b)=1$. Set $s=pr/(ab)$.

Choose positive integers $E,F$ such that
$$
E\mid a,\qquad EF\equiv1\bmod t,\qquad 4F\mid3Es .
$$
With $A=a/E$, $B=bF$, we have $t\mid A+B$ since $E(A+B)\equiv a+b$ and $E$ is invertible. Also $pk/(AB)=3Es/(4F)$ is integral. Thus
$$
h=\frac{3Es}{4F}\frac{A+B}{t},\qquad
\frac1{hA}+\frac1{hB}=\frac{t}{pk}.
$$
Replace the other three entries $p,u,v$ by $4k,hA,hB$ while retaining $r$. Indeed $1/r+1/(4k)=1/k$, and $1/k+t/(pk)=4/p$. Merge $r,4k$ to obtain $k,hA,hB$. The new ratio may have a common factor.

A simple instance is $t=11$, $4\mid a$, $E=4,F=3$. For $t=4\cdot3^j-1$ one may take $E=4,F=3^j$ when $4\mid a$ and $3^{j-1}\mid s$ for $j\ge1$. The test uses divisions of the given triple. There is no guarantee that a suitable triple for $3/p$ occurs. In particular the obvious $(p,p,p)$ never supplies $4\mid r$ at these odd primes.

## The escaping calculation

At the prime above, $r=107343612$, $u=987792699008676$, $v=7120996793206186869$ yield $t=35$, $a=4\cdot33503$, $b=3p$. Here $E=4,F=9$ work. The four-term intermediary is
$$
(107343612,\ 322030836,\ 740744626116706,\ 192240987454551100554).
$$
The merged triple starts at $80507709$. Pasky's example starts at $80507708$. I found the input by testing the first 100 possible first denominators for both numerators 3 and 4 and looking for a common split. The implication from the supplied triple to the output is direct. The search that suggested the triple used knowledge of the target, so it supplies no general existence proof.

The [new forward search](../scripts/thirds.py) takes only $p$ as mathematical input. It inspects multiples of four above $p/3$ and below $p$, constructs the ratios for $3/p$ and tests the change. Within the first three such values it finds the example above and also a second output $(80507709,919891541158341586,741338734181274)$. The search still enumerates factorizations of candidate inputs. The symbolic construction above does not need that search.

**Control for ordinary rescaling.** The script also reaches all four [earlier misses](Blind.md) at $t=35,35,47,35$, respectively. But the first hits there all have $E=F=1$. In this case $4\mid s$ and the $3/p$ triple can simply be multiplied by $3/4$. This is a representation of $12/p$ scaled twice. Those four successes alone give no evidence for the benefit of changing the ratio.

**A symmetry to keep.** For the general rule retain the two factors before reducing the new ratio. The arrow is reversible. Start the reverse move at $bF:A$, use $F,E$ in that order and interchange $\alpha,\beta$. The equality $\alpha Es=\beta Fw$ gives the reverse scale and the result is $b:EA$. This observation lets one test whether the input was selected independently of an output. It also shows that reversing a known hit cannot supply a missing one.

~~~python
from fractions import Fraction as Q
from math import gcd
p = 322030801
r, u, v = 107343612, 987792699008676, 7120996793206186869
def total(*xs):
    return sum(Q(1, x) for x in xs)
assert total(r,u,v) == Q(3,p)
g, t, k = gcd(u,v), 3*r-p, 3*r//4
a,b = u//g, v//g
E,F = 4,9
s, rem = divmod(p*r, a*b)
assert rem == 0 and t == 35 and gcd(t,p*r) == 1
assert a % E == (E*F-1) % t == (3*E*s) % (4*F) == 0
A,B = a//E, b*F
h = (3*E*s//(4*F))*((A+B)//t)
assert total(p,u,v) == total(4*k,h*A,h*B)
assert total(k,h*A,h*B) == Q(4,p)
assert (k,h*A,h*B) == (80507709,740744626116706,192240987454551100554)
~~~

## Source refresh

December 13 Chicago, December 14 UTC. The main prior obstruction is [Pasky z85](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/DESCENT.md). I checked [Dagal on two-term replacement](https://arxiv.org/abs/2003.13229), [Ventas on ceiling fractions](https://arxiv.org/abs/2605.04551v3), [Jiang's withdrawn v2](https://arxiv.org/abs/2609.09204v2), [Hughes's fixed-shift Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984), [Adeel's certified range update](https://github.com/Adeel-19U/erdos-straus-lean/commit/04bb7c5a57c1e1a5a28e51befa6cf1692a258baf), [AI results](https://github.com/RakTikoo/erdos-straus-certified-results/commit/2baed8e2c80637dd1e0923cd9313e29e33e61bc9) and [notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). The searches do not establish priority. No external conjecture is an input.
