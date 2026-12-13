# Which intervening fractions can force Type II?

[Lean proof](../ESC/FareyPath.lean) · [Remainder pair](RemainderPair.md)

There is an exact two-level test using the right list alone. It explains which unit fractions would force QuickII. A family below shows that **even a consecutive pair in the full sampled lists can have arbitrarily large determinant** while both endpoints, every intervening denominator, and an arbitrarily long initial block fail these local tests. The family has QuickII hits elsewhere. The global implication under failure of *all* QuickII tests is still open.

## The two levels, checked in Lean

For $p=4M+1$ prime in a Mordell class put $F_b=\lfloor p/b\rfloor$, $r_b=p\bmod b$. Take either of the following lifts.
$$
(B,R)=(F_b+1,b-r_b)\quad\text{or}\quad (F_b+2,2b-r_b).
$$
Then **QuickII is equivalent** to finding $b>0$ and such a lift with
$$
1\le t\le b,\qquad 4t\mid B,\qquad R\mid b+t.
$$
Indeed [Negative.of_quick](../ESC/Negative.lean) gives $p+R=4btd$, $R\mid b+t$, after ordering the two opposite factors so $t\le b$. Therefore $0<R\le2b$ and $B=4td$ is one of the two stated quotients. Conversely put $Ru=b+t$. Then
$$
pu+t=(Bu-1)b,\qquad 4tu\mid(Bu-1)+1,
$$
so [quick_of_linear](../ESC/Remaining.lean) applies. This direction works even above these levels or with $t>b$. See `FareyPath.exact`, `lifts` and `quick`.

At the second level $R>b$, so the bounded test forces $u=1$ and $t=R-b$. At the first level the corresponding unit fraction $1/u$ lies below $R/b$, with determinant $t$. For any proposed left point $L/a$ set $c=aR-bL>0$. The precise test for the unit fraction to lie **strictly inside** the gap is
$$
L/a<1/u\quad\Longleftrightarrow\quad Lt<c
$$
by `inside`. In particular every right quotient $B\equiv0\pmod{4k}$ excludes $R\mid b+t$ for every $t\mid k$ under QuickII failure. No assumption that $1/u$ is a sampled remainder is needed.

## Why a local edge argument fails

The following construction is on paper. Fix any height $K$. Take any prime $q>\max(K,7)$, let $N=8q$, and choose a nonsquare $w\bmod q$. Choose arbitrarily large $z$ with
$$
z\equiv7\pmod8,\qquad z\equiv-w\pmod q,\qquad z>1+2qN .
$$
Choose arbitrarily large primes $p$ by CRT and Dirichlet satisfying
$$
p\equiv1\pmod{\operatorname{lcm}(840,z,4\operatorname{lcm}(1,\ldots,q-1))},
\qquad p\equiv w\pmod q,\qquad p>Nz^2 .
$$
The moduli are coprime and $q$ is the least positive nonresidue by reciprocity. We can also impose $p\equiv-1\pmod\ell$ at a fresh prime $\ell\equiv3\pmod4$ to ensure QuickII elsewhere, by taking $s=\ell$, $a=u=1$ in `quick_of_linear`.

Take
$$
a=(p+z)/N,\quad j=z^{-1}\bmod N\  (1\le j<N),\quad
c=(jz-1)/N,\quad b=(pa+c)/z.
$$
These are integers since $p\equiv-z\pmod N$ and $p\equiv1\pmod z$. We have $2q<c<z$, $a>z^2$, and $b>pc$. Then
$$
F_a=N-1,\quad F_b=0,\qquad
\frac{r_a}{a}=1-\frac za <1-\frac pb=1-\frac{r_b}b,
\qquad bz-pa=c .
$$
These are matching quotient buckets modulo 8, and the oriented determinant is $c$. The large determinant cannot divide $N/4=2q$. This example keeps both small determinants compatible with the character filter. If the determinant had been 1 or 2, the coefficient $d=N/(4c)$ would respectively have been $2q$ or $q$, both of negative character.

**No intervening sample.** Every fraction $h/m$ strictly between the two endpoints has distance at least $1/(am)$ from the left endpoint, but less than $c/(ab)$. Thus $m>b/c>p$. Its quotient is 0, so it cannot be a left point in the prescribed bucket. For a right point the coordinate must be $1-p/m$, which is strictly increasing. Since $b$ is the very first integer above $pa/z$, no such point intervenes. In fact $c$ is the least determinant available from this same left point and any right index above $p$.

**No local QuickII certificate.** Every index above $p$ has both quotient lifts in $\{1,2\}$ and so fails. This includes $b$ and every intervening denominator even in the unsampled Farey sequence. At $a$ the lifts are $N,N+1$. Only the first could work and it requires $t\mid2q$ with $z\mid a+t$, hence $z\mid1+Nt$. This contradicts $z>1+2qN$. For $2\le m\le K$, $F_m\equiv0\pmod4$ because $p\equiv1\pmod{4m}$, and $F_1\equiv1\pmod4$. Thus all those indices fail too.

Consequently a proof through these lists needs a way to select special gaps or propagate to genuinely different denominators. The example does not rule out choosing another edge or using the absence of QuickII away from this path.

## Comparisons

The targeted refresh checked [OpenAI/math PR 8](https://github.com/openai/math/pull/8), [arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269), [Pasky's work](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Adeel's Lean work](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a) and [a solver notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). GitHub code, OpenAlex and arXiv queries on Farey neighbors and Egyptian fractions yielded no verified construction of the matching endpoints. The [December 8 exceptional-set revision](https://arxiv.org/abs/2611.14167v2) is an aggregate result. The proof here uses integer quotient restrictions and the exact determinant, independently of a norm estimate.
