# Rational scaling and a complementary divisor

Allow a smaller odd prime $q<p$ to supply two denominators multiplied by **any common positive rational**. Consider the reduced ratio $a:pb$ with $(a,pb)=1$.

Assume $q\nmid ab$. Put $F=a+pb$, $m=4ab$. A source exists exactly when some $t\mid F$ has $qt+1=mpc$ with $c$ positive integral. Indeed, writing the source denominators as $x,ha,hpb$ gives
$$D=mph-qF>0,\quad xD=qh apb,\quad D(4x-q)=q^2F.$$
Write $D=q^i d$ with $i\in\{0,1,2\}$, $d\mid F$, and $t=F/d$. Then $4x=q+q^{2-i}t$, and $apb$ is coprime to $qd$. Thus $mp$ divides $qt+1,t+1,t+q$ in the three respective cases. If $ab$ is even then $F,d$ are odd and $qd$ is invertible modulo $mp$. Otherwise $4x=q+q^{2-i}t$ provides the factor of four, coprime to $apb$. The latter two are impossible by $t\le a+pb$ and $q<p$. Conversely take $h=cd$ and $x=qmpc/4$.

This forces $a>b$ apart from $a=b=1$. Indeed
$$pb(4acd-q)=qa+d.$$
If $a\le b$ then $d=qF/(mpc-1)<p$ since $F<mp-1$. Thus $b(4acd-q)\le a$, forcing equality and $a=b=1$ by coprimality. For a primitive Type I triple $(uca,ucb,p cab)$ with $a+b=ue$ and $e\ge3$, this excludes both mixed pairs from sources coprime to their ratios when $u\le\min(a,b)$ except for ratio $1:p$.

## Starting at the smaller prime

Inspect a pair of its denominators with ratio $a:pb$. If $qF\equiv p\bmod m$, then $d=F/t\equiv-qF\equiv-p\bmod m$. Thus $d\mid F$ and $K=(p+d)/4$ is divisible by $ab$. Taking $C=(p+d)/m$, the target denominators are $K,Cta,Ctpb$. If $\chi(a)=\chi(b)=1$ and $\chi(q)=-1$ the offset $d$ is negative by $d\equiv-qa\bmod p$.

| $p$ | $q$ | $a,b$ | $t,d$ | $c$ | $(qF-p)\bmod m$ |
|---|---|---|---|---|---|
| 3049 | 2269 | 4,1 | 43,71 | 2 | 0 |
| 4201 | 3673 | 8,1 | 183,23 | 5 | 0 |
| 4729 | 3779 | 5,4 | 901,21 | 9 | 50 |

The first two rows satisfy the three character conditions. The last has a genuine source but no divisor of $F=3\cdot7\cdot17\cdot53$ congruent to $-p\bmod80$, by checking the sixteen products.

At $p=39769$ every mixed ratio misses even rational scaling from a smaller prime. Among the 61 sorted triples of [ScaleSource](ScaleSource.md), reduce all three pairs and orient any mixed pair with $p$ in the second coordinate. There are 116 distinct $(a,b)$ and 2378 divisor choices $t\mid F$ in total. For each test the primes of $ab$ below $p$ and, for odd $t$, the least nonnegative residue $q=-1/t\bmod mp$ when prime below $p$. For each $i=0,1,2$ retain only positive integral $h=(qF+q^iF/t)/(mp)$ with $q^iF/t\mid qhapb$. No choice survives. The source 2 has only $(1,2,2)$, impossible at this ratio. The nonmixed pair in the earlier rational example remains valid. These checks are outside Lean.

The source test still needs a prime carrying the ratio and complementary congruence. It does not follow from solvability at all smaller primes. The live refresh included [Trybushnyi](https://arxiv.org/abs/2611.14167v2), [Jiang, withdrawn](https://arxiv.org/abs/2609.09204v2), [Lean](https://github.com/Adeel-19U/erdos-straus-lean), [AI](https://github.com/RakTikoo/erdos-straus-certified-results) and [notebook](https://github.com/Tne-max/erdos-straus-solver) searches.

[Reproduce the numerical obstruction](../scripts/quotient_checks.py).
