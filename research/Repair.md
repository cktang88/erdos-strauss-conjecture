# Changing both denominators at a multiple

December 12, 2026 UTC. [Lean proofs](../ESC/Repair.lean) · [Earlier scaling test](Strategy.md) · [Factor row](TwoShift.md)

**Decision.** Retire the proposal to amplify a small Type II index by searching arbitrary multiples and changing both other terms to multiples of $p$. Such a replacement can exist. Up to a cubic threshold it reproduces the ordinary dual test exactly. Up to a quadratic threshold every hit is already visible in the dual or factor row. Allowing just one new multiple of $p$ gives a separate square test below.

## Which source solutions can retain a given denominator?

Take positive $p,i$ and $q=4i-1$. At $mp$ use a [dual event](../ESC/Amplify.lean) with first denominator $ty$, where $0<t<m$. Its certificate is

$$q t y=mpi+r,\qquad r\mid i^2.$$

This is `ESC.Repair.Source`. By `Source.realize` it gives $4/(mp)=1/(ty)+1/(mpi)+1/(mpk)$ for some positive $k$. Multiplication by $m$ lets us keep $1/y$ and distribute the excess $(m-t)/(ty)$ over the two remaining terms.

Necessarily $qy>pi$. If $\gcd(p,qy)=1$, this inequality is also sufficient for **arbitrarily large** multipliers by `sources_iff`. Take arbitrarily large $d$ with $qyd\equiv1\pmod p$, set $t=id$, $m=(qyd-1)/p$ and $r=i$. Thus finding more sources for the same $y$ cannot improve the target arithmetic.

## Two new multiples of the prime

Suppose $p=4M+1$ is prime and the target is

$$\frac4p=\frac1y+\frac1{pj}+\frac1{pl},\qquad 1\le j\le l.$$

The source bound gives $jl<i(j+l)$ and hence $j<2i$. Also $y<p$ since $p/y=4-1/j-1/l\ge2$. Clearing denominators gives $y\mid jl$. Writing $w=jl/y$ yields

$$pw+j+l=4jl,\qquad w\mid j^2,\qquad (4j-1)(4l-1)=4pw+1.$$

Indeed $w\mid j+l$ and $w\mid jl$. These are exactly the data of the factor row. If $j\le i$, the associated dual divisor $c=j^2/w$ gives a hit through $i$. Otherwise set $d=j-i$. Since $dl<ij$,

$$pw d=((4j-1)l-j)d<(4i-1)j^2\le (4i-1)(i+1)^2d.$$

The last step uses $(i+1)^2d-j^2=(d-1)(i^2-d)\ge0$. This proves the following pointwise results.

* `double_bound` gives a dual hit through $i$ or a factor hit with $i<j<2i$ and $pw<(4i-1)(i+1)^2$.
* `double_two_rows` therefore restricts the second alternative to $w\le i$ when $p\ge(4i-1)(i+1)$. In particular the [adaptive obstruction](Adaptive.md) to simultaneous short hits also blocks such repairs in its stated conditional range for large $p$.
* `double_iff_dual` gives exact equivalence to a dual hit through $i$ when $p\ge(4i-1)(i+1)^2$. For the reverse direction even $4i-1<p$ suffices. A dual hit at $j\le i$ supplies the target, whose $y$ satisfies $qy>pi$ because $1/j+1/l>1/i$. Use the source construction above.

The second alternative matters. At $p=1201$, $i=7$, $m=1487$, $t=1484$, $r=7$, one can keep $y=312$ and use $j=8,l=39$. The dual row misses through 7 but $w=1$ works. This is `example_1201`.

## Allowing one multiple instead

For $p\equiv1\pmod4$ prime, take a Type I triple $x,y,pz$ with $x\le y$ and $p\nmid xy$. Since $1/x+1/y<4/p$, we have $2y>p$. Thus even $i=1$ can supply $y$ by `sources_iff`. The entire issue is completion.

Put $S=x+y$, $D=y-x$. Clearing denominators gives $(4z-1)xy=pzS$, so $4z-1=pe$ for $e\equiv3\pmod4$. Coprimality of $e,z$ gives $S=eb$, $xy=zb$. Hence $D^2+b=S(S-p)$, forcing $S=p+v$ with $v>0$. This is `sum_parameters`. Conversely, `solve_sum` needs only

$$p+v=eb,\quad e\equiv3\pmod4,\quad b>0,\quad D^2+b=(p+v)v.$$

Indeed $S^2-D^2=(pe+1)b>0$ is divisible by four, giving positive integral roots $(S\pm D)/2$. The construction proves solvability without requiring that the resulting triple be primitive.

**An additional exclusion on paper.** At a residual prime with no Type II solution one needs $v\ge5$. Write $h=(e+1)/4$. Since $e\mid p+v$, the cases $v=1,4$ give a dual hit with $r=h,1$ respectively. For $v=2$, reducing $eD^2=(p+v)(ev-1)$ modulo 8 gives $e\equiv7\pmod8$ since $p\equiv1\pmod8$ and $D$ is odd. For $v=3$ the same identity modulo 3 gives $e\equiv2\pmod3$ since $p\equiv1\pmod3$. In these cases $v\mid h$ so $r=vh\mid h^2$ and $e\mid p+4r$. The formalization checks the sum identities and the positive construction. The exclusion of these four values is a written deduction. It gives no proof that a larger $v$ passes the square test.

## Comparison

I refreshed arXiv, OpenAlex, DataCite and GitHub searches, including Lean and notebook projects. [Pasky's archive](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/notes/z84/CAP_TO_ZERO.md) investigates a different relaxation allowing a rational denominator. Its estimates with positive cap do not imply integral completion. [Trybushnyi's sieve, Lemma 2.1](https://arxiv.org/abs/2611.14167v2) provides events at composite inputs. The calculation here is pointwise and removes the multiplier completely. [Dahan, Theorem 2.1](https://arxiv.org/abs/2611.08717) supplies the factorization underlying the third row. The [claim and notebook audit](ClaimsUpdate.md) still applies to the unchanged [Auro Zera head](https://github.com/Suro-One/auro-zera_Erdos-Straus_proof/blob/2ee8a7ea72f92a599ef19a90b98e74a1dfef8360/auro-zera-proof.lean#L754). I found no new result supplying a pointwise lower bound. Lean 4.36.0 reported only standard axioms for all eleven public theorems in this module.
