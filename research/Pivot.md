# A change of marked denominator between two numerator changes

A direct construction on paper. It starts with three positive fractions for $1/p$ and changes the numerator twice. Its first change works for every odd $p\ge3$. The second can fail, even after trying the full family below.

Choose $f\mid(p-1)/2$, put $e=2f-1$, $n=p-(p-1)/(2f)$ and take $m\mid n$ such that $e\mid 2m+1$. At least $f=m=1$ is always available. Define
$$
d=n/m,\qquad b=fd,\qquad c=(b+1)/e,\qquad t=(2m+1)/e.
$$
Since $2mb=ep+1$ and $2m\equiv -1\pmod e$, the number $c$ is integral. We have $2mc=p+t$ and $c+p=bt$.

**First change.** Start with the following denominators for $1/p$ and change to the second row for $2/p$.
$$
\begin{array}{c|ccc}
1/p & p(ep+1) & 2m(c+1) & md(c+1)\\
2/p & pmb & mc & mbc
\end{array}
$$
Mark the first column. Subtracting its reciprocal leaves $e/(ep+1)$ above and $e/(mb)$ below. Indeed $f(2+d)=e(c+1)$ and $1+b=ec$. This changes the ratio $2:d$ to $1:fd$ with multipliers $2,f$ satisfying $2f\equiv1\pmod e$. The original offset is $ep^2$, so this uses cancellation of $p^2$ in the residual before the ratio change. Applying the existing ratio rule literally modulo $ep^2$ would be incorrect.

**Pivot.** Mark $mc$ instead. The raw offset strictly decreases from $ep^2$ to $t\le 2p+1<p^2$. The other two denominators in the order $mbc,pmb$ now have ratio $c:p$ after division by $mb$. This decrease rules out an immediate reversal if subsequent pivots must decrease the raw offset. It gives no further step when the next test fails.

**Second change.** Try positive $E,F$ satisfying
$$
2\mid E,\quad E\mid c,\quad 2F\mid mE,\quad EF\equiv1\pmod t.
$$
Then $A=c/E$, $B=pF$, $w=mE/(2F)$ and $h=w(A+B)/t$ are positive integers. In fact $E(A+B)\equiv c+p\equiv0\pmod t$ and $E$ is invertible. Since $wAB=pmc/2$, the three denominators $mc/2,hA,hB$ represent $4/p$. This is the ordinary ratio rule at the second mark. No prior solution enters either step.

| $p$ | $f$ | $m$ | $d$ | $c$ | $t$ | $E$ | $F$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3361 | 1 | 1 | 1681 | 1682 | 3 | 58 | 1 |
| 322030801 | 3 | 127 | 2113063 | 1267838 | 51 | 8866 | 1651 |

The outputs are $(841,950330,110139970)$ and $(80507713,508352221785122,1890049481162931447084154)$. The last entry in each starting row and the first entry in each intermediate row are odd, excluding ordinary halving. The larger example has $t=51\nmid p-1$. The construction does not imply failure of other routes at these primes.

**Limit.** At $p=2521$ the only admissible $(f,m)$ are $f=1$ with $m\mid1261$, $f=2$ with $m\mid1891$, and $(14,13)$. Only $f=1$ gives even $c$. The four resulting $(m,c,t)$ are $(1,1262,3),(13,98,27),(97,14,195),(1261,2,2523)$. Among the respective 3, 12, 6 and 4 pairs $(E,F)$ obeying the divisibilities, none gives $EF\equiv1\pmod t$. All four $m$ are odd, so allowing odd $E$ with $2\mid mE$ cannot help here. The intermediate row can be constructed without the first row. The decrease alone gives no induction. A possible next test would allow a first ratio $2a:d$ so the intermediate pair is $a:fd$ instead of $1:fd$.

**Source check on December 13 Chicago time.** [Pasky z107](https://github.com/pasky/erdos-straus/blob/89752005d0c30e3515dbe4e49887d30711f3cc20/STATUS.md) retains the [z85 closure example](https://github.com/pasky/erdos-straus/blob/89752005d0c30e3515dbe4e49887d30711f3cc20/notes/z85/DESCENT.md). This construction starts from a new triple for $1/p$ and makes no connectivity claim about that pool. The scan included [Dahan](https://arxiv.org/abs/2608.24035v2), [Trybushnyi](https://arxiv.org/abs/2611.14167v2), [adjacent numerators](https://github.com/DiVitoTommaso/egyptian-fractions-depth/commit/175b2921309137a98f9bc0351b0752f479b43ae5), [Lean](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [a catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), and [notebook metadata](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). No external assertion is needed in the derivation.

Exact check of the full specified family at the small obstruction and first successes at the other two inputs, using SymPy only for positive divisor lists.

```python
from fractions import Fraction as Q
from sympy import divisors

def check(p):
    for f in divisors((p-1)//2):
        e, n = 2*f-1, p-(p-1)//(2*f)
        for m in divisors(n):
            if (2*m+1) % e:
                continue
            d = n//m
            b = f*d
            c, t = (b+1)//e, (2*m+1)//e
            assert e*c == b+1 and 2*m*c-p == t < e*p*p
            source = p*(e*p+1), 2*m*(c+1), m*d*(c+1)
            second = p*m*b, m*c, m*b*c
            assert sum(Q(1,x) for x in source) == Q(1,p)
            assert sum(Q(1,x) for x in second) == Q(2,p)
            for E in divisors(c):
                if E % 2:
                    continue
                for F in divisors(m*E//2):
                    if (E*F-1) % t:
                        continue
                    A, B = c//E, p*F
                    h = (m*E//(2*F))*((A+B)//t)
                    result = m*c//2, h*A, h*B
                    assert sum(Q(1,x) for x in result) == Q(4,p)
                    return f, m, E, F

assert check(2521) is None
assert check(3361) == (1,1,58,1)
assert check(322030801) == (3,127,8866,1651)
```

## The two opposite inverses

The following broader rule permits any positive $a$ in the intermediate ratio. It also removes the requirement that the intermediate triple be reached from the particular $1/p$ sources above. It characterizes this family of even multipliers, not every possible change of numerator.

[HalfPivot.pair_iff and route](../ESC/HalfPivot.lean) start with $p+s=4X$, $p,s>0$. The following conditions on $D,R$ suffice to construct both a triple for $2/p$ and a triple for $4/p$,
$$
DR\mid X^2,\qquad 2D\equiv-1\bmod s,\qquad 2R\equiv1\bmod s.
$$
They are equivalent to the existence of a factorization
$$
X=am\ell A,\qquad m\ell=Fd,\qquad s\mid2a^2m+1,\qquad 2\ell F\equiv1\bmod s .
$$
Indeed, put $g=\gcd(D,X)$, $a=D/g$, $U=X/g$. Since $D\mid X^2$, coprimality gives $a\mid g$. Set $m=g/a$. Now $R\mid mU^2$. Take $\ell=\gcd(R,U)$, $F=R/\ell$, $A=U/\ell$. Then $F\mid m\ell$ by the same cancellation, so take $d=m\ell/F$. Conversely $D=a^2m$, $R=\ell F$ work and $X^2=DRdA^2$.

At first denominator $2X$ for $2/p$, the other terms have denominator ratio $2\ell A:pa$ with multiplier $m(2\ell A+pa)/s$. The numerator change with $E=2\ell$ sends this to $A:paF$ with multiplier $d(A+paF)/s$, and changes $2X$ to $X$. Thus the [mixed construction](MixedFrame.md) has $N=(aF)^2d=DR$ here. If both $D,R$ already divide $X$, [HalfPivot.ordinary](../ESC/HalfPivot.lean) gives QuickII for primes $p\equiv1\bmod12$. Only a pair using at least one divisor outside $X$ can address the residual case.

[Replay the checks](../scripts/mixed_frame.py). The two examples use $(D,R)=(1,29)$ and $(127,7318883)$. For $2521$ every first denominator from all nine triples fails the broader pair criterion. This is exhaustive because the constructed triple contains $X$. At that prime the [auxiliary construction](Auxiliary.md) succeeds instead.
