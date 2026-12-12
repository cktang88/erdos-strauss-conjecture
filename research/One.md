# Unit quotient in the inverse test

For a prime $p\equiv1\pmod4$, consider a zero-lift hit in [Inverse.lean](../ESC/Inverse.lean) with $c=1$. This is exactly the Type I family $a=1$ in [Elsholtz–Tao, Remark 2.5](https://arxiv.org/pdf/1107.1010v6#page=13). **Under Dickson's prime tuples conjecture, for each fixed bound $B$ there are infinitely many primes passing all four initial filters that admit such a hit, yet every such hit has all three parameters $u,r,t>B$.** This obstructs a uniform cutoff. It leaves universal existence open.

[Lean verification](../ESC/One.lean) · [Review of the argument](reviews/One.md) · [Lean review and boundary cases](reviews/OneLean.md)

## Exact identification and finite test

Write $p+r=4gu$. Then $rt=4g+1$ gives

$$p=urt-u-r,\qquad r\equiv t\equiv3\pmod4,\qquad u,r,t>0.$$

Conversely these conditions give $4g=rt-1$, which exceeds both $r$ and $t$ since $r,t\ge3$. Also $p\ge rt-1-r>(rt-1)/2$, so $2g<p$. In Remark 2.5 their $(c,e,f)$ equal $(u,t,r)$. The congruences follow automatically from $rt\equiv1$ and $p\equiv1\pmod4$. This is distinct from the [ED2 parameterization](Claims.md) with two denominators divisible by $p$.

For $m=\min(u,r,t)$ monotonicity gives $m^3-2m\le p$. Thus it suffices to check these three rows up to that bound on the indicated coordinate. All divisors below are positive.

| Coordinate | Test |
|---|---|
| $u$ | Some $r\mid p+u$ satisfies $4u\mid p+r$. |
| $r=q\equiv3\pmod4$ | Some $g\mid (p+q)/4$ satisfies $q\mid4g+1$. |
| $t=q\equiv3\pmod4$ | Some $v\mid (qp+1)/4$ satisfies $q\mid v+1$. |

In the first row $u<p$ by the search bound for $p\ge5$. Since $\gcd(r,u)=1$, $r\mid u(4g+1)$ with $g=(p+r)/(4u)$ gives $t=(4g+1)/r$. The second row simply sets $u=(p+q)/(4g)$. For the third, $qp+1=(uq-1)(rq-1)$. Take $v=uq-1$ in one direction. In reverse put $u=(v+1)/q$, $g=(qp+1)/(4v)$. Then $4g\equiv-1\pmod q$ and $r=(4g+1)/q$ works. This bounds the number of inputs to factor, with no claim about factoring cost.

**Adjustable limits in Lean.** For a prime $p\equiv1\pmod4$, [`ESC.One.iff_rows`](../ESC/One.lean) allows three different exclusive limits $u<U$, $r<R$, $t<T$ with $U>0$ and
$$p+U+R<URT.$$
In the first row also require $u<p$. Taking all limits equal to the first integer $m$ with $m^3>p+2m$ recovers the common cutoff. The proof of the conditional obstruction below is on paper.

## Escaping all three bounded searches

Let $B\ge15$ be an integer and choose $L$ divisible by 840, every $4u(u+1)$ for $1\le u\le B$, and every $q(q+1)$ for $q\equiv3\pmod4$, $3\le q\le B$. Use the least common multiple so all prime factors of $L$ are at most $B+1$. Seek $p\equiv1\pmod L$ such that $p$ and all of

$$ A_u=\frac{p+u}{u+1},\qquad F_q=\frac{p+q}{q+1},\qquad H_q=\frac{qp+1}{q+1} $$

are prime. Repeated forms are included once. Then $A_u\equiv1\pmod{4u}$ and $F_q,H_q\equiv1\pmod q$.

* Every divisor of $p+u$ is congruent modulo $4u$ to some divisor of $u+1$. None equals $-p\equiv-1$ there since $u+1<4u-1$.
* Write $j=(q+1)/4$. Divisors of $jF_q$ or $jH_q$ are congruent modulo $q$ to divisors $d$ of $j$. We have $d\le j<q-1$. Also $5\le4d+1\le q+2<2q$, and $4d+1\ne q$ by reduction modulo 4. These exclude the second and third rows.
* For $q=3,7,11,15$, $x=(p+q)/4=jF_q$. Every divisor of $x^2$ is congruent modulo $q$ to a divisor $d$ of $j^2$. For $j=1,2,3,4$ the respective lists are $\{1\}$, $\{1,2,4\}$, $\{1,3,9\}$, $\{1,2,4,8,16\}$. Direct substitution gives $q\nmid j+d$ and $q\nmid4d+1$ throughout. These are exactly the two failures at each initial offset.

To ensure that a hit exists, take a prime $U>B+1$ and by Dirichlet a prime $R>UB$ with $R\equiv-1\pmod{4U}$. Impose

$$p\equiv1\pmod{LU},\qquad p\equiv-U\pmod R.$$

Now $T=(p+U+R)/(UR)$ is integral and satisfies $T\equiv3\pmod4$, so $(U,R,T)$ is a hit. It remains to justify simultaneous primality. Substitute $p=p_0+LURn$ from these two congruences into the forms. They are integral linear polynomials with positive slopes. For any prime $\ell\ne R$, choose $n$ with $p\equiv1\pmod{LU\ell}$ by solving a linear congruence modulo $\ell$ after dividing $p-1$ by $LU$. Every form is then 1 modulo $\ell$ since its denominator divides $LU$. At $R$ the denominators are units, and all numerators are nonzero modulo $R$ since $u,q<U$ and $1<Uq<R$. Thus no prime divides the product at every integer. Distinct forms are nonproportional since they all take value 1 at $p=1$. Dickson now supplies infinitely many suitable primes.

## Evidence and scope

[Elsholtz–Tao](https://arxiv.org/abs/1107.1010v6) report verification of this family for primes $p\equiv1\pmod4$ below $10^{14}$, citing [Bello-Hernández, Benito and Fernández](https://arxiv.org/html/1010.2035v2). The latter's larger $2\cdot10^{14}$ bound concerns the full equation. My independent scan below $5\cdot10^7$ found no miss. It tested $g=1,2,\ldots$ with $2g<p$, stopping on $(-p\bmod4g)((-p)^{-1}\bmod4g)=4g+1$. This is finite evidence only.

The simultaneous-primality argument adapts [Casafranca's construction](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#L153-L161) for unbounded initial shifts. Here one must also control the $u$ and $t$ rows and preserve an actual unit-quotient hit. The argument gives no examples where all $g$ fail and imposes no failure of the full Type II search.
