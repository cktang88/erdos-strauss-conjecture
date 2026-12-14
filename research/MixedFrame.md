# Different signs at different prime powers

There is a simpler rule than building all three integer vectors in [the auxiliary construction](Auxiliary.md). An ordinary modular inverse is needed to make the vectors integral. **Its square suffices to make the three denominators integral.** At a composite offset the two requirements differ.

[Lean](../ESC/MixedFrame.lean) · [Two-step construction](Pivot.md) · [Exact checks](../scripts/mixed_frame.py)

## The construction

Choose positive integers $s,a,b,L,A$ satisfying
$$
 d=Ls-b^2>0,\qquad (2ab)^2\equiv1\pmod s,\qquad p=4Aad-s>0 .
$$
An odd $s$ permits a separate sign for $2ab$ on each prime power. There is no need to find $s$ by factoring $4a^2d+1$. For example, take $s=(2ab-1)(2ab+1)$ before choosing $A$.

The identity
$$
4a^2d+(2ab)^2=4a^2Ls
$$
gives $s\mid4a^2d+1$ and hence $s\mid A+pa$. Set
$$
e=(4a^2d+1)/s,\qquad v=(A+pa)/s=Ae-a .
$$
Then the denominators are
$$
\boxed{x=Aad,\qquad y=Avd,\qquad z=pavd}.
$$
This follows by addition since $4Aavd=p(a+v)+A$. [MixedFrame.solve](../ESC/MixedFrame.lean) uses the ratio $A:pa$. The sign relaxation does not make the original vector formulas integral. The construction here is arithmetic.

For $p=87481$ take $(s,a,b,L,A)=(75,53,4,1,7)$. Then $d=59$ and $2ab\equiv49\bmod75$, equal to $+1\bmod3$ and $-1\bmod25$. The result is $(21889,25531660,16911051838340)$. At this same first denominator $X=21889$ there is only one $N\mid X^2$ with $75\mid4N+1$, namely $53^2\cdot59$. The only possible $a$ with $a^2\mid N$ and $N\mid aX$ is 53. The least conventional representative up to sign is 29 and gives $L=12$. The finite uniqueness and the absence of the two-step split on that row are Python checks. The existence of the solution is in Lean.

**A comparison across all rows of one prime.** Take $p=225289$. There is no conventional choice at $L=1,2,3$ in either sign, at any first denominator. There is exactly one mixed choice with $b\ge0$ in that range,
$$
(s,a,b,L,A)=(375,2,31,3,172).
$$
Here $2ab=124$ is $+1\bmod3$ and $-1\bmod125$. The resulting triple is $(56416,33906016,88821539984)$. The positive example is [checked in Lean](../ESC/MixedFrame.lean). The uniqueness and conventional exclusion use the [exact replay](../scripts/mixed_frame.py) outside Lean. The 53 sorted triples give 133 possible first denominators. At each $X$ the replay enumerates $N\mid X^2$ with $s\mid4N+1$, then $a^2\mid N$, $N\mid aX$, $d=N/a^2$ and $b^2=Ls-d$. The proof that this is exhaustive is the displayed construction. Other methods also solve this prime.

## What to construct from the input

For a prescribed $p$ and positive $a,b,L$, put $q=4AaL-1$. The row condition is equivalent to
$$
pL+b^2=q d,\qquad s=(d+b^2)/L.
$$
In the reverse direction $q\equiv-1\bmod L$ already gives $L\mid d+b^2$. The extra condition is that $s$ can be formed as $s_+s_-$ with $s_\pm\mid2ab\mp1$. For odd $s$ this is exactly the square-root condition by coprimality. Constructing the two factors separately is useful only if the resulting row is the one required by $p$.

**Automatic exclusion on the remaining branch.** Suppose $p=4M+1$ is prime, $3\mid M$ and QuickII fails. Then necessarily
$$
b^2\nmid AaL^2 .
$$
Otherwise set $g=\gcd(L,b^2)$, $u=b^2/g$, $a'=L/g$. We have $q\mid a'p+u$ since $q$ is prime to $g$. Also $u\mid Aa g$ by cancellation of $(L/g)^2$ against $b^2/g$, so $ua'\mid AaL$. This gives a [linear Type II witness](../ESC/Remaining.lean) with $q+1=4AaL$. In particular $b=1$ and all choices $b\mid L$ are redundant there. This exclusion is checked by [MixedFrame.redundant](../ESC/MixedFrame.lean).

## A family with unbounded separation

[MixedFrame.separation](../ESC/MixedFrame.lean) works for **every** $m\ge2$. Take
$$
 a=m,\quad b=4m+1,\quad s=4m^2b^2-1,\quad d=s-b^2,\quad e=4m^2-1.
$$
There are arbitrarily large primes $p\equiv1\bmod m$ on the progression $p=4Amd-s$ with $p\equiv2\bmod b$. Indeed $Q=4md$ is coprime to $s$ since $4m^2d+1=se$. Also $Q-s\equiv2\bmod b$ and $b$ is odd. Apply Dirichlet to $Q-s$ modulo $Qb$. Three things hold at once.

1. The new construction uses $L=1$. For the **same** $m,d,s$, either sign of an ordinary inverse requires $L\ge b^2+1$. The least absolute representative is $c=2mb^2$ since $2mc=s+1$ and $2c<s$. The bound is attained since $d+c^2=(b^2+1)s$.
2. No factorization $m^2d=DR$ has $2D\equiv-1$, $2R\equiv1\bmod s$. Otherwise $2D\ge s-1$ and $2R\ge s+1$, giving $se=4DR+1\ge s^2$ although $e<s$. This excludes the [change from numerator two](Pivot.md#the-two-opposite-inverses) at this product.
3. The offset index $j=(s+1)/4=m^2b^2$ cannot divide **any** power of $p-1$, since $p-1\equiv1\bmod b$. This statement concerns the selected index.

One can take $m$ divisible by $840 B!$. At the resulting primes, [typeI_avoid_one and typeII_avoid_one](../ESC/SieveDepth.lean) exclude every linear Type I coefficient $d'\le B$ and every linear Type II modulus $s'\le B$, respectively. The length-one construction survives both exclusions. This corollary combines the checked results on paper. It does not assert full Type II failure.

## What the theorem leaves open

[MixedFrame.conjecture_iff](../ESC/MixedFrame.lean) removes the ordinary prime reductions, the two complete Type II tests, the inverse-pair transfers and the cases $L\le3$. For a prime surviving those tests one must supply some $L>3$ and compatible data. The converse direction uses the known Type I data and takes $b=2ad\bmod s$, so allowing arbitrary $L$ recovers the full problem. The family above prescribes $p$ through a progression. It does not prove that a given prime lies on a suitable progression.

## A comparison for the whole unordered triple

**Paper extension.** For any fixed $m\ge2$, arbitrarily large auxiliary parameters $b$ give triples for which neither ordering of the two denominators prime to $p$ permits a conventional inverse of bounded length. Neither ordering admits the two-step split. This uses a different choice of $b$ from the Lean theorem and makes no claim about other solutions at the same prime.

Keep $a=m$, $e=4m^2-1$, $s=4m^2b^2-1$, $d=e b^2-1$. Choose arbitrarily large odd $b$ with $\gcd(b,4m-1)=1$ and $d$ squarefree. Here is an elementary existence argument. At 2, every odd $b$ gives $d\equiv2\bmod4$. For each odd prime $q$ dividing $4m-1$, choose a unit class modulo $q^2$ avoiding $d\equiv0\bmod q^2$. Among $q(q-1)$ units there are at most two forbidden roots, since a root modulo an odd prime is simple. At every other odd prime $q$ the same upper bound of two applies, including zero roots when $q\mid e$. By CRT the finite restrictions up through $Y$ have density bounded below independently of $Y$ by a positive constant, using convergence of $\prod_{q>2}(1-2/q^2)$ and the fixed extra restrictions. For $1\le b\le B$, primes $q>Y$ with $q^2\mid d$ remove at most
$$
2B\sum_{q>Y}q^{-2}+2\pi(2mB)
$$
choices. Here the sum runs over primes. Take $Y$ large first and then $B$ large, using $\pi(2mB)=o(B)$ at fixed $m$.

As above let $Q=4md$. Now $Q-s\equiv1-4m\bmod b$, so Dirichlet applies to $Q-s$ modulo $Qbm$. This yields arbitrarily large primes with $A\equiv1\bmod bm$. Take $p>s$ and $A\ge2$. Then $(A,m)=(A,v)=1$ since $v=Ae-m$. The first two denominators are prime to $p$ since $x<p$ and $sv=A+pm$ with $0<A<p$.

**Why the parameters cannot be changed cheaply.** In the ordering $(x,y,z)$ the product $N$ is intrinsic,
$$
N=\frac{x^2}{s y-p x}=m^2d.
$$
Indeed $s y-p x=A^2d$. In any construction of this form the candidate $a'$ must satisfy $(a')^2\mid N$ and $N\mid a'x$. Thus $m\mid a'$ by $(A,m)=1$. Squarefreeness forces $a'=m$. In the reversed ordering the new offset $s'=4y-p$ satisfies $s'e=4v^2d+1$ and $s'm=A+pv$. The identical argument forces $a'=v$. The denominator divisible by $p$ cannot be used first, since $p\mid x$ forces $p\mid s$ and then $p\nmid ad$, so $p\mid A$ and all three denominators would be multiples of $p$.

The first ordering has conventional minimum $b^2+1$ as before. In the second, $2vd$ is the least absolute inverse of $2v$ up to sign, since $4v^2d=s'e-1$ and $4vd<s'$ by $4(A-1)vd>p$. The minimum is therefore $de$. Both grow with $b$. The split obstruction applies in both orders since $e<s<s'$. In fact the transfer in [HalfPivot](../ESC/HalfPivot.lean) has $N=(aF)^2d=DR$ in its own notation, so this excludes all those transfers producing this triple.

## Starting with a prescribed prime

Here is an unconditional start with one divisibility left. It also explains why taking the entire first factor is too restrictive. Let $p$ be odd, fix $a\ge2$ coprime to $p$, a parity $\epsilon\in\{0,1\}$, and a positive odd $h$ coprime to $2a$. Take
$$
 r\equiv hp+2a\epsilon\bmod4a,\qquad r>1,\qquad (r,h)=1.
$$
Such $r$ are automatic by CRT, for example by imposing $r\equiv1\bmod h$. Also $(r,2a)=1$. Take the least positive $b$ satisfying
$$
 2ab\equiv1\bmod h,\quad 2ab\equiv-1\bmod r,\quad b\equiv\epsilon\bmod2.
$$
Thus $b<2hr$ and $s=r(2ab-1)/h$ is integral. The signs agree with the requirements above. Multiplying $s+p$ by $h$ and using the congruence for $r$ gives $4a\mid s+p$. At $L=1$ and $a\ge2h^2$ even positivity is automatic,
$$
 h(s-b^2)=b(2ar-hb)-r>0.
$$
Indeed $2ar-hb>2r(a-h^2)\ge2r$. Only $s-b^2\mid(p+s)/(4a)$ is left for this start.

For $h=L=1$, allowing **all** positive lifts $b$ still fails at $1201$ and $2521$. At $18481$ the parameters $(s,a,b,r)=(623,3,15,7)$ work. The [replay](../scripts/mixed_frame.py) tests this subfamily against the exhaustive list of possible low-length data. In the mixed example at $225289$, $h=41$ and $r=125$. Thus starting by taking the entire factor $2ab-1$ can miss the decisive sign choice. For general $L$ the two checks before the last division are $Ls>b^2$ and the same square congruence. The CRT construction supplies the latter.
