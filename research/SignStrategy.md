# What all positive products can buy

[Original projection](ProjectiveTensor.md) · [Primitive cells](AllColumns.md) · [Restricted span](NeutralSpan.md) · [Open implication](Remaining.md)

**Decision.** There is a prescribed family of positive whole products that exhausts the improvement possible from *any* positive products. With that family a successful binary span certificate always reduces to **one** opposite cell and positive columns. Extra positive relations can repair false separating signs. They cannot eliminate the true one without an arithmetic construction of an opposite cell. This is an exact theorem on paper. It does not rule out proving existence by a genuinely new global identity among the cells.

## Lean scope

[SignedShift.reflection](../ESC/SignedShift.lean) and [SignStrategy.character](../ESC/SignStrategy.lean) verify the rigidity of multiplicative signs on $1,\ldots,p-1$. The latter uses a Euclidean descent. For $xy>p$ write $p=ky+r$ and $z=xy\bmod p$. Compare $xr$ with $-kz$ modulo $p$. The products $(x,r)$ and $(k,z)$ are lexicographically smaller, and reflection gives $f(r)=f(ky)$. Cancellation proves the induction step. The quotient-space argument and comparison below are on paper. [Referee checks](reviews/SignStrategy.md) cover both proofs.

## Exact comparison

Let $p=4M+1$ be a prime in the six Mordell classes, $N$ its least positive quadratic nonresidue, and $\chi$ its quadratic character. Use $\nu$ for prime exponent parities. Take **any subset** of the projective pairs, with both divisor labels from the same row. The direct row has $4K=p+t$, $0<t<p$, and the reciprocal row $4K=pt+1$, $t>0$. We may restrict to direct equal pairs. For each pair $a,b$ include the column $\nu(ab)$. Either $a\equiv b$ or $a\equiv-b$ modulo $t$, exclusively, as both are units and $t\equiv3\bmod4$.

Adjoin only these whole classes, selected independently of the orientations.
$$
\nu(2),\qquad \nu\big(j\,|p-4j|\big)\quad(1\le j<p/2),
\qquad \nu(pt+1)\quad\text{at each occupied reciprocal row}.
$$
All have positive character by $p\equiv1\bmod8$ and reduction modulo $p$. No prime factor of a positive product receives that sign individually. The following are equivalent.

1. The pair columns can generate $\nu(N)$ with *some* additional columns of positive character, even if those are chosen after seeing the array.
2. The pairs can generate it with just the specified family.
3. One pair column suffices with the specified family.
4. At least one selected pair is opposite.

The same result holds with the signed shifts replaced by $\nu(n(p-n))$ for $1\le n<p/2$. A span means finite sums, also when given infinitely many candidates.

## The prescribed shifts generate every reflection

Use $[n]$ for $\nu(n)$ modulo the span of the first two kinds of columns. Then $[ab]=[a]+[b]$, $[2]=0$, and $[j]=[|p-4j|]$. Put $h=(p-1)/2$ and let $D$ be doubling on residues up to sign, a permutation of $1,\ldots,h$ given by $D(z)=\min(2z,p-2z)$.

For $x=D(z)$ one has $p-2x=|p-4z|$. Hence the error $E(x)=[x]+[p-2x]$ is $[x]+[z]$. If $z<p/4$ this vanishes by $x=2z$. If $z>p/4$ it equals $E(z)$ by $x=p-2z$. A nonzero error would force the entire backwards orbit above $p/4$. There the permutation acts by $z\mapsto p-2z$. On a cycle of length $m$, $3z-p=(-2)^m(3z-p)$ forces $3z=p$, impossible. Thus $E(x)=0$ throughout. Every reflected pair $n,p-n$ has an even member $2x$ and $[2x]=[x]=[p-2x]$. This proves $[n]=[p-n]$.

## Reflection forces the full character on the small integers

Let $V$ be the space on primes below $p$, and $W$ the span of the first two kinds of columns, contained in $V$. The following proof also works for $W$ generated just by all reflections. Define $F:\mathbb F_p^\times\to V/W$ by evaluating $[n]$ at the least positive representative. Reflection gives $F(-b)=F(b)$.

Claim $F(ab)=F(a)+F(b)$. Induct on the representative $a$, for all $b$ simultaneously. At $a=1$ this is immediate. For $1<a<p$ the $a$ distinct circular points
$$0,b,2b,\ldots,(a-1)b\pmod p$$
have a gap of integral length $c<p/a$ since $a\nmid p$. Subtracting its endpoints gives $db\equiv\pm c\bmod p$ for some $1\le d<a$, including a gap across zero. Induction at $d$ applied twice gives
$$
F(d)+F(ab)=F(dab)=F(ac)=F(a)+F(c)
=F(a)+F(d)+F(b).
$$
Here $ac<p$ allows ordinary factorization, and reflection absorbs the sign. Cancellation proves the claim.

The image spans $V/W$ since it contains the images of all primes below $p$. It kills squares, so the quotient has dimension at most one. The nonzero character $\chi$ annihilates $W$, giving equality and determining the quotient. Equivalently, for $1\le n<p$, $[n]=0$ when $\chi(n)=1$, and $[n]=[N]$ otherwise. One need not assume a candidate separating sign is periodic. Periodicity on these representatives follows from reflection. The argument is constructive by recursive substitution using the smaller multiplier $d$.

## Proof of the comparison

By [sign transfer](../ESC/SharedLabel.lean), $\chi(ab)$ is $+1$ on equal pairs and $-1$ on opposite pairs. Thus (1) implies (4). For (4) to (3) on the direct side both divisors are already below $p$ since $K<p/2$. The quotient calculation gives $[a]+[b]=[N]$.

On the reciprocal side cancel the gcd, preserving parity and opposition, and order the resulting divisors $a'<b'$. By [normalize and bound](../ESC/AllColumns.lean), $K=a'b'd$ and $2a'dk<p$ with $kt=b'+a'$ and $k\ge1$. Consequently $d<p$. In fact
$$
\nu(ab)+\nu(pt+1)=\nu(d),\qquad \chi(d)=\chi(ab)=-1.
$$
The small quotient applies again. No bound on $b'$ is needed. The other implications (3) to (2) to (1) are immediate. The same reduction to $d$ holds for unequal labels of equal orientation with $kt=b'-a'$. Identical labels give zero directly.

## Consequences for the work queue

Take all reciprocal pairs and only direct equalities, as in [NeutralSpan](NeutralSpan.md). Then the augmented span succeeds exactly when a reciprocal opposite pair exists. At $p=8761$ this repairs the false separator because such pairs already exist. For instance at 47, $K=9\cdot38\cdot301$. Adding the whole row gives $\nu(301)$ from $\nu(9\cdot38)$, and $301$ and $17$ have the same negative character. This example admits Type II solutions.

Under **full** failure of QuickII the augmented span is equivalent to $\operatorname{Sol}(p)$. The direction from an opposite pair is [Row.hit](../ESC/SharedLabel.lean). Conversely [quick_or_tight](../ESC/Remaining.lean) gives a tight Type I witness from a solution. Its relations $sv=ap+u$, $s+p=4uad$, $ue=a+v$ give $pe+1=4avd$ and $e\mid a+v$, a reciprocal opposite pair. No known example here satisfies the premise. The equivalence uses the whole family above and makes no minimality claim for the smaller list $p+4j$, $1\le j<N$.

**Stop adding positive columns as an existence argument.** Any purported improvement using further positive products can be replaced by the displayed family and a single violating cell. For a genuinely independent application, prescribe a collection of arithmetic pair indices *before* determining the signs. Require an identity proving the product of their normalized reciprocal coefficients $d$ is $N$ times a square modulo $p$ without first identifying any opposite pair. A direct equal column adds nothing to this quotient. The [parameter identity](../ESC/AllColumns.lean) gives $\chi(d)=\operatorname{sgn}(p-4adk)$ at a primitive reciprocal pair $a<b$. Thus an unsigned count or a construction confined to $4adk<p$ cannot supply this identity. If no mechanism forces a crossing, prioritize the independent [remainder construction](DyadicSupport.md). This argument concerns binary prime parity and arbitrary positive sign relations. It does not constrain all possible applications of tensor geometry.

## Literature check

The December 13 refresh found an adjacent rigidity argument in [Mangerel's Goldbach-type paper](https://arxiv.org/abs/2404.12117) and its [Fourier formulation, §2.1](https://arxiv.org/html/2412.17199v1#S2.SS1). Exact reflected signs of the Liouville function lead to dilation constraints. Here the signed-shift reduction and short circular-gap proof use arbitrary prime parity labels and no analytic assumption. The [OpenAI arithmetic tensor manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269) treats shared indices with an independent resource comparison. The [subset-residue formalization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/DeterministicSubsetResidues.lean) has different supply hypotheses. I also checked [Adeel's witness lower bound](https://github.com/Adeel-19U/erdos-straus-lean/blob/91ef9392639e68c097af2cf242dca29322aa7443/optimality/Optimality/WitnessLowerGR.lean), [Pasky's inverse study](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/Z62_INVERSE.md), [Trybushnyi's revised exceptional-set result](https://arxiv.org/abs/2611.14167v2), GitHub Lean listings and [the solver notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). These checks supplied no pointwise product identity. The above deductions are independent of external code and make no claim of priority.
