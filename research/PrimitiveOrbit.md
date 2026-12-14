# Vieta orbits with all but two denominators controlled

This is a paper calculation for [the balanced orbit problem](VietaOrbits.md). It gives an integer test on the seed and a family of false positives for all the preliminary conditions. It leaves open how to **generate** a successful seed for every prime.

## Integer Euclidean decoding

Fix a prime $p≡1$ modulo four and a positive balanced rational representation $(x,y,z)$ of $4/p$. Set $A=yz,B=xz,C=xy$. Then
$$
16ABC=p^2(A+B+C)^2,\qquad
J_x(A,B,C)=((B+C)^2/A,B,C).
$$
The new first entry equals $16BC/p^2-2(B+C)-A$. Consequently the condition $A,B,C∈ℤ[1/p]$ is invariant in both directions. When it holds, the gcd $g$ of the three entries after stripping all powers of $p$ is invariant too. Indeed at every other prime the minimum valuation cannot fall, and the reverse jump gives equality. Also require all coordinates $x,y,z$ to be 2-adically integral. This is invariant because $4x/p-1$ is then a 2-adic unit. Reject seeds failing either condition.

After permuting require the valuations of $x,y,z$ at $p$ to equal $(1,1-H,1-K)$ with $H,K≥1$ coprime. Necessity follows from the forward valuation rule in the orbit note. The starting pair $(1,1)$ after a possible first Type II jump evolves by adding one entry to the other. Conversely this test forces successful valuation descent. For $H<K$ we have
$$
v_p(4x/p-1)=v_p(x/y+x/z)=H.
$$
Jump at $x$ and swap the first two coordinates. The new pair is $(H,K-H)$. For $K<H$ exchange the last two entries first. Thus descent stops at $(1,1)$.

This works directly on integers. Write
$$
(A,B,C)=g(p^{2-H-K}a,p^{2-K}b,p^{2-H}c)
$$
where $a,b,c$ are positive integers prime to $p$. The step for $H<K$ replaces
$$
(a,b,c)\longmapsto (b,(b+p^{K-H}c)^2/a,c).
$$
Exact division follows from the pair-product invariance. At $(1,1)$ we have
$$
16gabc=(a+p(b+c))^2.
$$
Here $a,b,c$ are pairwise coprime. A common prime of two divides the third by the displayed equation, contradicting primitivity.

## The obstruction is a coprime split

Since $a$ divides $(b+c)^2$, reducing $a/(b+c)=u/v$ to lowest terms gives
$$
a=d u^2,\quad b+c=d u v,\quad 16gbc=d(u+p v)^2.
$$
Indeed if $m=\gcd(a,b+c)$, then $u$ divides $m$ and $d=m/u$. From $x=p(A+B+C)/(4A)$ and its cyclic analogues, the two candidate triples are
$$
\left(\frac{p(u+pv)}{4u},\frac{du(u+pv)}{4b},\frac{du(u+pv)}{4c}\right),\qquad
\left(\frac{u+pv}{4v},\frac{pdv(u+pv)}{4b},\frac{pdv(u+pv)}{4c}\right).
$$
At two, the first entry forces $u,v$ odd and $4∣u+pv$. Write $L=(u+pv)/4$. Since $bc$ is coprime to $pduv$, either triple being integral forces $bc∣L$. Equivalently $bc∣g$ by $gbc=dL^2$.

If this last test passes, set $r=L/(bc)$. The candidates become
$$
(p b c r/u,ducr,dubr),\qquad (b c r/v,pdvcr,pdvbr).
$$
Their only reduced denominators are **exactly** $u,v$ respectively, since $p∤u$ and $\gcd(uv,L)=1$. Hence the orbit hits exactly when $u=1$ or $v=1$. In particular the preliminary tests through $bc∣g$ suffice whenever $b+c$ has at most one distinct odd prime factor. They also suffice if its odd part is a product of two distinct primes both congruent to three modulo four, since $uv≡3$ modulo four. The check $bc∣g$ is automatic if $bc$ is squarefree, by the same identity.

## Infinitely many false positives

For any prime $p=1201+1504t$, $t≥0$, take
$$
(b,c,u,v,d,r)=(8,47,11,5,1,4+5t).
$$
Then $u+p v=4bcr$ and $b+c=duv$. The first triple above represents $4/p$, has valuations $(1,0,0)$, integral pair products and is 2-adically integral. Here $r<p$, the first coordinate exceeds $p$ and the third is $88r<p/2$. Its balanced center thus decodes back to it. The pair products are $g(du^2,pb,pc)$ for $g=dbcr^2$, so every preliminary test passes. Both candidates miss, with denominators 11 and 5. These primes occur infinitely often by Dirichlet's theorem, also if $t$ is restricted to multiples of 840 since 1201 is coprime to $1504·840$. This refutes sufficiency of the preliminary tests even in the Mordell classes. It says nothing against other orbits at those primes.

The [exact arithmetic check](../scripts/primitive_orbit.py) recovers all 276 known triples in the orbit controls. For 83 of them $b+c$ has at most one distinct odd prime factor. These checks start from solutions. For a construction one still needs a mechanism producing compatible primitive weights. Choosing $u=1$ or $v=1$ by hand in $4bcr=u+pv$ just returns the original Type I or II problem.

## Sources checked December 13, Chicago

[Generalized Markoff graphs](https://arxiv.org/abs/2611.24452v2) concerns transitivity for generating pairs over finite fields. [Orbits of p-adic flows](https://arxiv.org/abs/2611.24982v1) addresses integral analytic flows. Neither abstract gives a rational orbit meeting all the local integrality conditions. Live GitHub queries returned [Risager](https://github.com/mrisager/Markov/tree/8609545a8251aec8d2649fba20b39ce2409ce885), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), [Markov notebooks](https://github.com/lloyd-todaro/UC_Davis_Math_Lab_Markov_Triples) and [Egyptian fraction notebooks](https://github.com/Tne-max/erdos-straus-solver). This was a metadata scan. OpenAlex returned 429 and the problem page returned 403. No external code is used here.
