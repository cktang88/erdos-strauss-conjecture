# A barrier to descending between the two rows

[Second prime](SecondPrime.md) · [Earlier adaptive construction](Adaptive.md) · [Finite check](../scripts/switch_rows.py)

**Conditional on Dickson's conjecture.** Fix an integer $A\ge3$. For every sufficiently large prime $q$ there are infinitely many solvable primes $p\equiv1\pmod{840}$ whose least positive quadratic nonresidue is $q$ and for which **every** offset $t\equiv3\pmod4$, $0<t\le q^A$, has no two opposite divisors in either
$$p X_t=p(p+t)/4,\qquad K_t=(pt+1)/4.$$
Opposite means $t\mid a+b$, even without requiring $ab$ to divide the input. This concerns these two tests. In particular, starting with all $q$ initial reciprocal offsets marked by $q$ (each below $4q^2$), any number of decreasing switches between the two rows fails, even with free choice of row at every smaller offset. Enlarging the block by any fixed power of $q$ encounters the same obstruction.

There are two parts. **The local construction is unconditional** and makes any success require splitting a particular affine cofactor. Simultaneous primality of the cofactors uses Dickson and is outside Lean. No claim is made about every other test, for example the third Type II row in the earlier construction.

## Two counting lemmas

Write $t=4h-1$. When considering two divisors $a,b$ of $h$, cancel their gcd in a congruence modulo $t$, since $h$ is a unit there. We can thus take $h=abm$ for positive $m$.

1. For any integer $R\ge2$ there are at most $R^{1/2+o(1)}$ possible offsets $t=4abm-1$ such that $nt=Ra+b$ for positive $n$. Indeed $3nabm\le Ra+b\le Ra+nabm$ gives $2nbm\le R$. Put
$$d=4nbm-R=(n+b)/a>0.$$
If $n,b\le\sqrt R$, then $d\le2\sqrt R$. Each $d$ fixes the product $nbm$ with $R^{o(1)}$ ordered factorizations, and $a$ is determined. Otherwise, by symmetry of the rearranged equation $da=n+b$ in $n,b$, assume $n>\sqrt R$. Then $bm\le\sqrt R$, so there are $R^{1/2+o(1)}$ pairs $b,m$. For each, $d\mid4bm(n+b)-d=4b^2m+R$ leaves $R^{o(1)}$ choices, determining $n,a$.

2. For any integer $Q\ge2$ there are at most $Q^{3/4+o(1)}$ offsets $t=4abm-1$ divisible by $Q$ with $t/Q\mid a+b$. Take $a\ge b$, write $nt=Q(a+b)$ and observe $3nbm\le2Q$. For $b\ge Q^{1/4}$ one has $nm\le Q^{3/4}$ and
$$(4nmb-Q)(4nma-Q)=Q^2+4n^2m.$$
Both factors are positive by the equation. The product bound on $nm$ and the divisor bound suffice. For smaller $b$, the multiples of $Q$ up to $Q^{7/4}$ already fit the claim. Above that threshold $a=t/(4bm)+1/(4bm)\gg Q^{3/4}$ since $bm\le2Q/3$. Hence $0<4nmb-Q=(Qb+n)/a\ll Q^{1/2}$ and the factorization argument of part 1 applies.

All uses of the divisor bound here concern integers polynomially bounded in $R$ or $Q$. The number of ordered factorizations into a fixed number of positive factors is bounded by a fixed power of the ordinary divisor count.

## Choosing one residue class at q

Take $B=q^A$. Choose $p$ congruent to 1 at high powers of all primes up to $2B$ other than $q$, and to a unit $c$ modulo $q^{A+1}$ with $(c/q)=-1$. These choices give $(q/p)=-1$ and all other primes up to $B$ have positive character at any large prime $p$ in the progression. We can take the other prime powers larger than $4B+4$. Write $h_0=h/q^{v_q(h)}$.

For $F=X_t,K_t$, set $e=v_q(F)$. First discard the classes with $e>A$ at any offset. Each of at most $B$ offsets excludes at most two classes modulo $q^{A+1}$, so the discarded proportion among nonsquare units is $O(1/q)$. Now the part of $F$ supported on primes up to $2B$ is precisely $D=h_0 q^e$, since $4F$ agrees with $4h=t+1$ at every other small prime power. Regard $F/D$ as one indivisible factor. We test all divisors built from $D$ and this factor, also allowing multiplication by $p$ in the fixed row.

**Case $q\nmid t$.** We have $p\equiv1\pmod t$. When $e=0$, $F/D\equiv q^{v_q(h)}\pmod t$ and all tested residues are represented by divisors of $h$. Two of these sum to at most $2h<t$. When $e>0$, $q\nmid h$, since otherwise $t\equiv-1\pmod q$ would force $c\equiv1\pmod q$. Then $F/D\equiv q^{-e}\pmod t$. Tested residues belong to
$$\{a q^i : a\mid h,\ -e\le i\le e\}\pmod t.$$
An opposite pair forces $t\mid q^r a+b$ with $1\le r\le 2e$ after cancellation. In fact $r$ must be odd. Every divisor $a$ of $h$ has Jacobi symbol $(a/t)=1$ by $t\equiv-1\pmod{4a}$. The symbol $(-1/t)$ is $-1$. For each $e\le A$ and odd $r\le 2e-1$, lemma 1 gives at most $q^{r/2+o(1)}$ such offsets. Each requires $c\equiv-t$ or $c\equiv-t^{-1}\pmod{q^e}$. Discard these classes, costing a proportion $O(q^{-1/2+o(1)})$ per choice of $e,r$.

**Case $q\mid t$.** Put $Q=q^{v_q(t)}$. Then $D=h$ on both rows. In the reciprocal row $K_t/D\equiv1\pmod t$. The fixed row has $X_t/D\equiv p\pmod t$ and with the extra factor $p$ an opposite pair requires $t\mid a p^i+b$ for $i=1$ or $2$. Since $p\equiv1\pmod{t/Q}$, lemma 2 gives at most $Q^{3/4+o(1)}$ offsets. For each offset the number of divisor pairs is $q^{o(1)}$ as $A$ is fixed. The equation $a c^i+b\equiv0\pmod Q$ fixes at most two classes modulo $Q$ since $q$ is odd and both coefficients are units. The discarded proportion is $O(Q^{-1/4+o(1)})$ per exponent.

All the discarded proportions sum to $o(1)$ for fixed $A$. This proves existence of the desired $c$ without any hypothesis on prime tuples.

## Specialization and scope

Also prescribe $p\equiv-1\pmod L$ for one prime $L>2B$, $L\equiv3\pmod4$. Then $p+1$ has a divisor $L\equiv3\pmod4$, giving a solution by [the elementary identity](DistinctRows.md). Explicitly, with $u=(L+1)/4$ and $v=(p+1)/L$, use denominators $uv,up,puv$.

In this arithmetic progression $p$ and all $X_t/D_X,K_t/D_K$ are integer affine forms with positive slopes and distinct roots in the $p$ coordinate, namely $0,-t,-1/t$. No prime in the modulus divides any value by construction, including $L$ since $1<t<L$. All other primes exceed $2B$, divide no slope and outnumber the forms. The system is admissible. Dickson gives infinitely many simultaneous prime values for this fixed system. Then the tests above check every divisor. The extra negative primes in the reciprocal progression can be arbitrarily large at every row where $e=1$. Freshness alone cannot provide a successful switch in this range under this hypothesis.

For a small concrete check choose $q=17$ and $p\equiv5\pmod{17^4}$ with the same rules for other small prime powers. The script checks both sets of residues for every $t\equiv3\pmod4$ below $4q^2$, giving 578 checks. Run `python3 scripts/switch_rows.py`. This verifies local avoidance only. A finite search for an actual simultaneous prime example has not produced one here.

## Sources

The starting points were [the earlier local obstruction](Adaptive.md), [Dahan's affine identity](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L3239-L3255), [Pasky's paired shift study](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/PAIRED_SHIFT_EXTRACTION.md) and [OpenAI's Jacobsthal bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/021.md). The last result concerns escaping prescribed prime factors. I also refreshed the December 12 releases and adjacent projects including [Adeel's Lean work](https://github.com/Adeel-19U/erdos-straus-lean/tree/e230a479cdfe023b193949850f746c7f0a1178c4), [covering trees](https://github.com/DiVitoTommaso/egyptian-fractions-depth/tree/175b2921309137a98f9bc0351b0752f479b43ae5) and [the finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). None is assumed for the counting lemmas.
