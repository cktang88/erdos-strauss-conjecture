# Small auxiliary lengths can all fail

The [mixed signs construction](MixedFrame.md) with $L\le5$ does **not** cover all Mordell primes. The following are exact finite computations outside Lean. Neither input is a counterexample to Erdős–Straus. Both have Type II solutions. For $(p,h,r)=(2457529,3,9)$ and $(124138249,60,6)$ we have $r\mid h^2$ and $4h-1\mid p+4r$.

| Prime $p$ | $p\bmod840$ | Normalized Type I records | Decompositions before reversing | Minimum $L$ | Minimizers over both orders |
|---:|---:|---:|---:|---:|---:|
| 2457529 | 529 | 187 | 241 | 4 | 19 |
| 124138249 | 529 | 190 | 258 | 6 | 3 |

At the second prime the three minimizers in the order $(s,a,b,d,A)$ are
$$
(155,1391,27,201,111),\quad (1015,346,22,5606,16),\quad (49271,8,531,13665,284).
$$
The third gives
$$
\frac4{124138249}=\frac1{31046880}+\frac1{78222614160}+\frac1{273532911380986080}.
$$
The [opposite inverse rule](Pivot.md#the-two-opposite-inverses) succeeds much earlier at $s=23$, $X=31034568$, $D=1552$, $R=177715561$. Here $DR\mid X^2$ but neither factor divides $X$. This prime passes the initial row tests at 3, 7 and 11. At $s=19$ the divisor $2047\mid ((p+19)/4)^2$ satisfies $19\mid (p+19)/4+2047$, so QuickII already succeeds. The computation leaves open whether the stronger hypotheses on the remaining primes force small auxiliary length.

## Why the replay is exhaustive

A mixed witness produces $x=Aad,y=Avd,z=pavd$ with $v=(A+pa)/s$, $s=4x-p$, $se=4a^2d+1$, $v=Ae-a$. Reversal exchanges $a,v$ while preserving $A,d,e$ and takes $s$ to $s'=4y-p$, where $s'e=4v^2d+1$. The reversed data may use a different length. Since $z\ge p$, the lesser of $x,y$ is at most $2p/3$. Call this lesser one $X$.

Scan $p/4<X\le2p/3$ and every $N\mid X^2$ satisfying $s=4X-p\mid4N+1$. Indeed $N=a^2d$ has those properties. Write
$$
g=\gcd(N,X),\quad a_0=N/g,\quad A_0=X/g,\quad d_0=g/a_0,\quad v_0=(A_0+p a_0)/s.
$$
These divisions are exact. Coprimality of $a_0,A_0$ and $N\mid X^2$ imply $a_0\mid g$. The last quotient equals $A_0(4N+1)/s-a_0$. Discard $a_0>v_0$. Every decomposition of the same $X,N$ has
$$
(a,A,d,v)=(j a_0,j A_0,d_0/j^2,jv_0),\qquad j^2\mid d_0.
$$
In fact $j=\gcd(a,A)$ since $N/X=a/A$. Conversely all such choices have the required products. For each one test $Ls-d$ and $Ls'-d$ for being nonnegative squares. Each square gives exactly one nonnegative $b$, with the required congruence since $4a^2d+1=se$ or $4v^2d+1=s'e$. Testing can stop above the best length already seen.

[Replay](../scripts/mixed_min.cpp) with a C++17 compiler supporting unsigned 128-bit integers. The scan starts with cutoff 100 and asserts a hit at or below that cutoff. The fixed inputs ensure $4N+1\le4X^2+1$ and $4A_0v_0d_0\le4X(X+p)$ fit in 64 bits. The square tests use exact binary search. A separate enumeration of all ordered factorizations $X=Aad$ over this interval, without the gcd reduction, recovered the same minima, counts and minimizers. At $2457529$ the [Python enumerator](../scripts/least_supplier.py) found 272 sorted triples, giving 613 distinct first denominators and zero hits for $L\le3$ by [the mixed test](../scripts/mixed_frame.py).

## Finite test at fixed $a,L$

For $p\equiv1\bmod4$ and positive $a,L$, there is a mixed witness with these two parameters exactly when the following procedure succeeds. If $\gcd(p,4a)>1$ it fails immediately. Otherwise try the $aL$ values
$$
0<k<4a^2L,\qquad pk\equiv1\bmod4a.
$$
Set $e=4a^2L-k$ and $W=(pe+1)/(4a)$. Seek $d\mid W$ with $e\mid4a^2d+1$ and $(kd+L)/e$ a positive integral square.

Indeed a witness gives $k=((2ab)^2-1)/s>0$, $k+e=4a^2L$ and $pe+1=4adv$. The congruence follows since $s\equiv-p\bmod4a$. The square is $b^2$. Conversely put $s=(4a^2d+1)/e$, $v=W/d$. Then $4ad(a+v)=e(s+p)$ and $\gcd(e,4ad)=1$. Thus $A=(a+v)/e$ is integral, $p+s=4Aad$, and $d+b^2=Ls$ follows from $kd+L=eb^2$. This converts the search over lifts of $b$ at fixed $a,L$ into a finite list of factorizations without any bound on the original lift.

## Sources checked December 13, Chicago

The revision scan led with [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [Dahan v2](https://arxiv.org/abs/2608.24035v2) and [a congruence system](https://arxiv.org/abs/2404.01508v3). OpenAlex returned the [December 12 composite-multiplier paper](https://zenodo.org/api/records/25137344/files/erdos_straus_super_order.tex/content), which concerns an exceptional set. Other checks included [Pasky z107](https://github.com/pasky/erdos-straus/tree/89752005d0c30e3515dbe4e49887d30711f3cc20), [Adeel E11](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [depth Lean code](https://github.com/planicrand/erdos-straus-depth-lean/tree/fbb8285101fc8c8fe4fcb91f1a691c131ac4c0c8), [an AI workbench](https://github.com/KokunoYumeto/erdos-straus-workbench/tree/67eef9516c69c5c7f6b51ac237f8d4cf47028649) and [notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). General web queries returned a redirect or challenge and the Problem 242 page returned 403. No external theorem is assumed here.
