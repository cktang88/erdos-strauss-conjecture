# A unique possible integral triple in each Markov orbit

**Paper result.** Fix a prime $p\equiv1\bmod4$. Work with all positive rational triples representing $4/p$. The natural Vieta involutions partition them into orbits, each with a unique balanced representative and **at most one integral representative** up to permutation. A deterministic procedure finds that integral representative or certifies that the orbit misses. It needs rational arithmetic and division by $p$ only.

For a balanced seed whose reduced denominators avoid $p$, an integral representative occurs in such an orbit **for some seed** exactly when
$$p=4u^2+2u-1\qquad (u\text{ odd and positive}).$$
All those hits are Type II. In particular the search for the remaining Type I case must start with a balanced seed having $p$ in a denominator.

## The real dynamics

Put $a=4\sqrt{yz}/p$, $b=4\sqrt{xz}/p$, $c=4\sqrt{xy}/p$. Then $a^2+b^2+c^2=abc$. The Vieta jump $a\mapsto bc-a$ gives exactly
$$
(x,y,z)\mapsto (x/t,ty,tz),\qquad t=4x/p-1.
$$
This stays positive, preserves the reciprocal sum and squares to the identity. It preserves all pairwise ratios modulo rational squares. No two integral triples are adjacent, since $x/t$ integral would require $4x-p\mid p^2$, impossible modulo four.

Call a coordinate short if it is below $p/2$. There is at most one. A jump at a short coordinate makes it long, a jump above the threshold makes that coordinate short, and equality gives the identity. Repeatedly jumping at the short coordinate ends at a balanced triple with all coordinates at least $p/2$. Indeed the product decreases by the factor $t<1$ with a positive lower bound $(p/4)^3$. In an infinite descent $t$ would approach one. The chosen coordinate and the next chosen coordinate, seen just before the current jump, would both approach $p/2$. Thus their reciprocals would exhaust $4/p$, making the third coordinate unbounded, impossible by the product bound. Each nontrivial edge has the same balanced endpoint under this algorithm, proving uniqueness. The path from a triple to the balanced center is forced.

## The $p$-adic dynamics

Write $v=v_p$. A positive integral triple has one or two coordinates divisible by $p$, by clearing denominators and $3/p<4/p$.

* If exactly one, call it $pW$. With the other coordinates $Y,Z$ we have $(4W-1)YZ=pW(Y+Z)$. Hence $4W\equiv1\bmod p$, giving $v(pW)=1$. There must be a short coordinate. Otherwise $Y,Z\ge(p+1)/2$ implies $1/(pW)\ge4/(p(p+1))$, forcing $4W=p+1$, impossible modulo four.
* If two, write $(X,pY,pZ)$. Then $s=4X-p>0$ and $sYZ=X(Y+Z)$. Since $p/X=4-1/Y-1/Z\ge2$, the coordinate $X$ is short. If $p\mid Y$ then $p\mid Z$ and conversely. Both would give $3/X\le s/X=1/Y+1/Z\le2/p$, impossible. Thus the valuations are $0,1,1$.

In Type I the valuation pattern is $1,0,0$. In Type II the forced first jump at $X$ makes the same pattern, with the one on the just moved coordinate. In either case, if another jump toward the balanced center occurs it chooses a coordinate of valuation at most zero. Indeed the one initially marks $pW$ or a coordinate just made long. Inductively, if the chosen coordinate has valuation $-a\le0$ and the others have valuations $1,-b$ with $b\ge0$, the new valuations in that order are
$$
1,\quad -a,\quad -a-b-1.
$$
The unique one marks the last jump and the sum of negative parts increases by $a+1$.

**Decoding any balanced seed.** While a negative valuation is present, require exactly one valuation one and both others nonpositive, then jump at the one. Require the sum of negative parts to decrease or reject. On reaching nonnegative valuations require the pattern $1,0,0$. Test integrality there and after one jump at the one. Every integral output would have forced this exact reverse path. At most one of the last two candidates can be integral. This proves both termination and the orbit assertion.

## Which balanced seeds avoid denominators divisible by $p$?

Such a seed could be reached from an integral point only by a single jump from Type II. Write $Y=Du,Z=Dv$, $u\le v$, $(u,v)=1$, so $sDuv=X(u+v)$. Hence $X=wuv$, $sD=w(u+v)$. As $(X,s)=1$, write $D=wh$, $hs=u+v$. The candidate balanced triple is
$$
(pX/s,\ wu(u+v),\ wv(u+v)).
$$
Balance implies $2wu(v-u)\le s\le u+v$. Equality $v=u$ is impossible since then $u=v=1$ and $s\ge3$. With $j=v-u>0$, we get $(2u-1)j\le2u$. The only possibility beyond $j=1$ is $u=1,j=2$, forcing $s=4$, impossible. Thus $j=1$, and $2wu\le s=(2u+1)/h$ forces $w=h=1$. This yields the stated polynomial with $s=2u+1\equiv3\bmod4$. Conversely take $(u(u+1),pu,p(u+1))$ and jump at the first coordinate. This gives the displayed balanced seed, unique up to permutation. For example $u=47,p=8929$ lies in the Mordell classes.

**Next question.** Given a balanced seed with valuation pattern $1,-a,-b$, can its forced path be made to cancel *all* other denominators? The $p$-adic test alone cannot imply this. At $p=5$ the balanced seed $(260/93,26/5,4)$ has pattern $1,-1,0$. Both candidate states survive the valuation test. The first has coordinate $52/23$ and the second has coordinate $92/55$, so neither is integral. The orbit theorem chooses a path, leaving selection of the orbit open.

The numerical control reconstructs all 276 sorted integral triples at nine primes, including 8929, starting from their balanced centers. It tests the reverse map on known outputs only.

[Reproduce the decoder checks](../scripts/vieta_orbits.py). The [geometric interpretation](Orthogonal.md) gives a real model for the move. Write $u,v,w$ for the residual vectors and $t=\|u\|^2/p$. Replace them by
$$
u/t,\qquad -u+\sqrt t\,(v+u/t),\qquad -u+\sqrt t\,(w+u/t).
$$
The parenthesized terms are orthogonal to $u$. Direct expansion gives the same mutual products $-p$ and the squared lengths plus $p$ scale by $1/t,t,t$. The square root need not be rational, so the integral embedding does not propagate automatically.

## Sources checked December 13, Chicago

The adjacent [Vieta jumping paper](https://arxiv.org/abs/2605.19083v2) classifies a two-variable rational equation. [Markoff-like surfaces](https://arxiv.org/abs/2509.02187v3) concerns finite fields, [the integral Hasse principle](https://arxiv.org/abs/2408.06846v1) concerns a family of surfaces, and [Risager's Lean project](https://github.com/mrisager/Markov/tree/8609545a8251aec8d2649fba20b39ce2409ce885) counts Markov triples. These supply context for the involution. No external theorem is used. I also checked [the Markov notebook](https://github.com/lloyd-todaro/UC_Davis_Math_Lab_Markov_Triples/blob/0cecc15b20e92bdfa7242992fc03613f7eb321d6/Algorithm_Implementation.ipynb), [Egyptian fraction notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420), [AI catalogue](https://github.com/RakTikoo/erdos-straus-certified-results/tree/2baed8e2c80637dd1e0923cd9313e29e33e61bc9), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [derekblair](https://github.com/derekblair/math-proofs/tree/210af353f3d165c5b15d45dde1bf2db48818f9df), [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) and [Trybushnyi](https://arxiv.org/abs/2611.14167v2) for overlap. OpenAlex returned 503 and some public search frontends challenged or redirected.
