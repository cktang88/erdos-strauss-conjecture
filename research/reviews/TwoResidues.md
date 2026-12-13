# Review of the two progressions

**Pass.** I reran [the Lean source](../../ESC/TwoResidues.lean), SHA-256 prefix f18de7d42b01, using Lean 4.36.0. The local axioms for `trial_iff` and `flip` are `propext` and `Quot.sound`. The additional axiom for `inverse`, `row` and `replace120121` is `Classical.choice`. The finite table uses kernel reduction. The equivalent rearrangements and independent checks below are on paper.

## Boundary cases

* A positive representative of $-b\bmod s$ is $s-(b\bmod s)$, with $s$ itself used at residue zero. Thus a divisor $d$ of $W^2$ satisfying $0<d\le W$ requires an index from 0 through $\lfloor W/s\rfloor$ inclusive. The last candidate can be too large. The final comparison to $W$ in the definition is necessary.
* If $0<s<p$ with $p$ prime and $p+s=AW$, both $A,W$ are units modulo $s$. The first progression expresses $Ar+1\equiv0\bmod s$ using $pk+1=AC$. For $rv=W^2$, multiplication by $v$ turns the same congruence into $v+pW\equiv0\bmod s$. Cancellation uses the unit $v$. At least one of $r,v$ is at most $W$ and the two tests may overlap.
* For the inverse formula assume **$0<k<A$ and $s>1$**. The general Lean equality alone allows a nonminimal $k$, even $A=1,k=0$ outside the application. Now
$$d_0=kW-C=(ks-1)/A$$
is integral and strictly between 0 and $s$, so is the least positive representative of the first class. Moreover $d_0\le W$ if and only if $(k-1)s\le p+1$. When the strict reverse holds only the complementary class remains possible. If $s=1$ the positive representative is 1.

## Transposing the first progression

The first class also has an independent divisor test. Fix $e=k+Aj$ with $j\ge0$ and put $C_e=(pe+1)/A$. For a positive first-class trial $d=d_0+js$ we have
$$es=Ad+1,\qquad eW=d+C_e.$$
In particular $\gcd(e,d)=1$, and $d\mid W^2$ is equivalent to $d\mid C_e^2$ by reducing the second identity modulo $d$.

Conversely, under $0<k<A$, take $e=k+Aj$ and search
$$d\mid C_e^2,\qquad e\mid d+C_e,\qquad (e-1)d\le C_e,\qquad 1<(Ad+1)/e<p.$$
Here $W=(d+C_e)/e$ is integral and $s=AW-p=(Ad+1)/e$, so the interval and $d\le W$ hold and the same coprimality proves the forward divisibility. This gives an entire fixed-$j$ test over all rows with $1<s<p$. It leaves the complementary class untreated.

## Numerical checks at 120121

Trial division confirms primality and $p\equiv1\bmod840$. Euler's criterion returns 1 on $1,\ldots,18$ and $-1$ on $19,23,37$. For $q=19$, $A=76$, $k=63$, $C=99574$, the interval $0<s<p$ consists of $1581\le W\le3161$. I enumerated all 52,291 positive divisors of $W^2$ over these 1,581 rows. None passes $s\mid76r+1$. Counting candidates before testing divisibility, I obtained 106 in the first progression across 26 rows, and 216 in the second across 128 rows.

~~~python
from sympy import divisors

p = 120121
W = range(1581,3162)
rows = [(w,76*w-p) for w in W]
assert sum(len(divisors(w*w)) for w in W) == 52291
assert not any((76*r+1)%s==0 for w,s in rows for r in divisors(w*w))
for first in (True,False):
    ns = [len(range(63*w-99574 if first else s-p*w%s,w+1,s)) for w,s in rows]
    print(sum(ns),sum(n>0 for n in ns))
~~~

Both $27424,92697$ are coprime to 19 and sum to $p$. Their norm quotients $(U^2+5\cdot19^2)/p$ are 6261 and 71534. The selected factors are $23$ in $38+27424$ and $37$ in $38+3\cdot92697$. Both replacements use **the least** representative of the first progression.

| $q$ | $k$ | $C$ | $W$ | $s$ | $d_0$ |
|---:|---:|---:|---:|---:|---:|
| 23 | 3 | 3917 | 1306 | 31 | 1 |
| 37 | 35 | 28407 | 816 | 647 | 153 |

For the transposed $j=0$ test, factoring $C$ at $q=19,23,37$ gives $2\cdot49787$, $3917$, $3\cdot17\cdot557$. After the two size comparisons there are respectively 3, 1 and 8 candidate divisors. The congruence leaves none, 1 and 153, respectively.

The theorem excludes the **short one-copy reflected rows** for 19. The [earlier analysis](../LeastSupplier.md) discusses the larger claims and the two-copy success. The prime already admits a direct opposite pair $(1,59)$ at offset 3 since $(p+3)/4=59\cdot509$. There is even a reciprocal pair $(1,23)$ there since $(3p+1)/4=23\cdot3917$. Thus these replacements demonstrate a change of the prescribed prime, without showing the existence of any input satisfying full Type II failure.

## Removing the first-class restriction by a second complement

**Pass on paper.** Fix prime $p\equiv1\bmod4$, $A=4q$ for $q>0$, $0<k<A$ with $pk\equiv-1\bmod A$. For *any* $j\ge0$ set $t=k+Aj$ and $C=(pt+1)/A$. Then $t\equiv3\bmod4$ and $\gcd(C,t)=1$. The following are equivalent.

1. There are $W,r>0$ with $s=AW-p$, $0<s<p$, $st=Ar+1$ and $r\mid W^2$.
2. Some $d\mid C^2$ satisfies $d\le C$ and $t\mid d+C$.

Indeed $tW=r+C$ gives $r\mid C^2$ and $r\equiv-C\bmod t$. Since $C$ is a unit there, $C^2/r$ has the same residue. Choose the smaller of the two as $d$. Conversely set $W=(d+C)/t$. Then $s=AW-p=(Ad+1)/t$ is a positive integer with
$$s\le(AC+1)/t=p+2/t<p+1.$$
Equality $s=p$ would imply $4\mid2p$. Thus $s<p$ and automatically $s\ge3$. From $st=Ad+1$ we have $\gcd(d,t)=1$, so $d\mid (tW)^2$ implies $d\mid W^2$. Take $r=d$. This strengthens the earlier test by permitting $d>W$. The complement used here is in $C^2$, distinct from the fixed-row complement in $W^2$, and can change the row $W$.

## Rotation script and controls

I ran [the rotation script](../../scripts/norm_rotation.py) with assertions enabled at SHA-256 prefix 759822c25a77. Independently, I used SymPy to enumerate the two roots of $-5N^2$ and to factor the labels. Both roots were coprime to $N$ in all three cases. I used Euler's criterion for signs, computed $-A^{-1}$ separately modulo each $s$ and tested positive representatives and complementary representatives up to $W$. This avoids relying on the formula involving $k$ to find a row. I also enumerated divisors of $C^2$ at $t=k$ separately.

| $p$ | $N$ | Number of $(q,W)$ tested with signed labels | Successful $q$ with plus labels | Successful $q$ with both signs | Successful $q$ at $t=k$ with both signs |
|---:|---:|---:|---|---|---|
| 120121 | 19 | 5000 | 23, 37 | 23, 31, 37 | 23, 31, 37 |
| 3072001 | 29 | 55430 | none | 109 | 109 |
| 21079081 | 31 | 289990 | none | 73 | none |

At 120121 the first hit in increasing $W$ for 31 has $W=969$, but its success at the least $t=39$ occurs at $W=970$, $s=159$, $r=50$. Thus the two minima should be kept distinct.

* At 3072001, $109\mid |2\cdot29-1436678|$. The only hit over these labels is $(q,W,s,r,t)=(109,7084,16623,4232,111)$, with $t=k$.
* At 21079081, $73\mid |2\cdot31-3\cdot9475737|$. The only hit is $(73,72189,107,193009323,526717031)$. Here $W^2/r=27$ and $t=131+292\cdot1803825$. In particular the complementary arm is needed at that $W$ and the least inverse misses every offered label.

Both new controls already satisfy QuickII. The fixed search succeeds at $(i,r)=(4,101)$ and $(1,41)$ respectively. These computations refute uniform restrictions on the signed rotation tests at all Mordell primes. They do not refute a claim requiring complete Type II failure or prove the unrestricted signed selection succeeds in general.
