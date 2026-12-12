# Review of sharing with composite inputs

**December 12, 2026 UTC.** I checked [Composite.lean](../../ESC/Composite.lean), [Lift.lean](../../ESC/Lift.lean) and [the note](../Composite.md) at SHA-256 prefixes `112adc8da508`, `b2295c9bbbbb` and `eff4005e249e`. **No gap found.** Lean 4.36.0 checked the source and reported only `propext`, `Classical.choice` and `Quot.sound` for `of_test`, `shared_iff`, `rigid`, `three_iff`, `shared_16267729` and the newly public `Lift.impossible`. The last proof is unchanged.

The question in `Lift.Shared q p` is whether there *exist* decompositions at both inputs with identical positive denominators $y,z$. No ordering or distinctness is required. Neither theorem transports an arbitrary solution at $q$. In particular, a minimal counterexample argument would still have to prove one of the arithmetic tests succeeds. For comparison I searched OpenAlex and GitHub for composite lifts and Lean divisor criteria. [Di Vito's reduced two-term criterion](https://github.com/DiVitoTommaso/egyptian-fractions-depth/blob/89321c2fdb7366d00aedf859f7a10a04ab2b51c4/egyptlean/Egyptlean/Basic.lean#L173) concerns one remainder. [Elsholtz and Tao](https://arxiv.org/abs/1107.1010v6) give a related character obstruction in Proposition 1.6. These comparisons give context for the ingredients. I have no priority claim for the combined criterion.

## Necessity and the character obstruction

Let $p$ be prime and $0<4N<p$. Write $g=p-4N$. Subtraction gives $pNX=gxX+pNx$. Thus $p$ divides $xX$. If $x=pu$, then $(N-gu)X=pNu$ and $0<N-gu<p$, so $p$ divides $X$ in either case. Write $X=pK$, $C=gK+N$. From $xC=pNK$ we get $C\mid pN^2$ by multiplying by $g$ and subtracting a multiple of $C$.

Assume $p\nmid C$. Then $C\mid N^2$, so $\gcd(C,g)=1$. Squaring $gK\equiv-N\pmod C$ gives $C\mid K^2$. Now $s=4K-1\equiv3\pmod4$. Each divisor $v$ of $K$ satisfies $s\equiv-1\pmod{4v}$, hence has Jacobi symbol $+1$ modulo $s$, including even $v$. Since $C$ splits into a product of two divisors of $K$ and $p+gs=4C$, the symbol of $p$ is $+1$ as well. Every divisor of $(pK)^2$ consequently has symbol $+1$. But the actual residual equation gives

$$ (sy-pK)(sz-pK)=(pK)^2. $$

Both factors are positive, and the first is congruent to $-pK$ with symbol $-1$. This contradiction holds for composite $s$ too. It matters here that the contradiction uses the *two-term* equation as well as the difference equation.

Hence $C=ph$, $h\mid N^2$, and $p\mid s$ because $p\nmid g$. Putting $e=s/p$ gives $K=h+Ne$ and $4K=pe+1$. The remainder $e/K$ is reduced. If $ey-K=uv$ with $u,v\mid K$, then $e\mid v(u+K/v)$, so $e\mid u+K/v$. The factorization exists because $ey-K$ divides $K^2$. Conversely, $a,b\mid K$ with $a+b=em$ give the stated $y=mK/a$ and $z=mK/b$. Also $x=NK/h=N+(N^2/h)e$ is integral. Positivity follows from $N>0$, $h\mid N^2$ and $4K=pe+1$. The reverse construction only needs $N,p>0$ and the test.

For $p=4M+1$, given a successful window $4K=pe+1$, a divisor $0<h<K$ of $K^2$ congruent to $K$ modulo $e$ really does give a valid source. Put $N=(K-h)/e$. Then $p-4N=(4h-1)/e>0$ and $h\mid N^2$ since $\gcd(h,e)=1$. At $p=37$ and $e=7$ the divisors of $65^2$ strictly below $65$ give residues $1,5,6,4$ modulo 7, missing $65\bmod 7=2$. This excludes that window only.

## Rigidity and independent checks

For $M$ even, $p=4M+1$ prime and $q=3M+1$, put $D=4M$. Here $M\ge2$ and $q<D$. The difference equation forces $Dx<pq$ and $x\le q$. Then $d=pq-Dx$ is positive, divides $(pq)^2$, and is prime to $p$ since $0<x<p$. Thus $dt=q^2$ and $d\ge q$, so $0<t\le q$. Cancellation of $q$ modulo $D$ uses both $q\equiv1\pmod M$ and oddness of $q$. It gives $t\equiv q\pmod D$, forcing $t=d=q$. Consequently $x=q$ and $X=pq$. Opposite divisors modulo 3 are equivalent to a divisor congruent to 2 since $q\equiv1\pmod3$. For $(q,p)=(901,1201)$ I checked $(x,X,y,z)=(901,1082101,306,16218)$ directly.

* I enumerated positive $x$ with $q<4x$ and $4(p-q)x<pq$, retaining integral $X=pqx/(pq-4(p-q)x)$. For $A=4x-q$, $B=qx$, I searched $B/A<y\le2B/A$ for integral $z=By/(Ay-B)$ and checked the cleared equations. For all 5,335 pairs with $q=4N<p<500$ and $p$ prime the complete sets of $(x,X)$ agreed with the arithmetic test. For the 68 even-$M$ cases with $p<2000$, they agreed with the singleton or empty set predicted by rigidity and the divisor condition.
* At $p=16267729$ I checked $M=4066932$, $8\mid M^2$, $8\nmid M$ and both equations at $(x,X,y,z)=(64092255650850,2050952306902100,4213300,117069550)$.
* Independently sieving primes below $10^8$ in the six stated classes and forming products of two divisors of $M+j$ for $1\le j\le4$ gave 11,250 survivors. Forming products of divisors of $N$ for $h$ and checking opposite residues of divisors of $K$ reproduced exactly the eight $L=0$ misses and first positive shifts $2,7,1,2,1,6,2,6$ in table order. I also substituted every row's witness into both original equations using integer arithmetic. These numerical checks give no uniform bound on $L$.

## Additional check at 171292489

I checked the appended example in [the expanded note](../Composite.md) at SHA-256 prefix `805ea78cc2cb`. The input is prime, congruent to 529 modulo 840, and both completion tests fail at each of the four offsets. I formed the set of products of two divisors of $N$ for each $L$. The first 98 values $0\le L<98$ left 279 candidate pairs $(L,h)$, all failing. The three further candidates at $L=98$ yielded exactly one success. Summing $\prod_{q^b\parallel K}(2b+1)$ gave 1,778,526 divisors across the 282 lists. Substituting the successful witness gave $4N=171292096$ and

$$ (x,X,y,z)=(18664746366604,8032130720707212496,52865072,225439033). $$

I checked both cleared equations directly. Separately I tested the opposite pairs of divisors of $K$ and, for each successful window, products $h$ of two such divisors with $h<K$ and $h\equiv K\pmod e$. Among $e=3,7,\ldots,31$ only 19 and 31 had opposite pairs. At 19 no product qualified. At 31 the unique qualifying product was $624100$, giving $L=20132$. Thus the two minima differ even when both searches are successful.
