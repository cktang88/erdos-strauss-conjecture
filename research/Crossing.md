# A proper cofactor split at two indices

[Lean proofs](../ESC/Crossing.lean) · [Reproduction](../scripts/crossing.py) · [Whole cofactors](Cofactor.md) · [Unit quotient](One.md)

**The same factor can reach the two target residues at different indices with the same auxiliary index.** At the prime $163249$ the source $u=2$ misses both targets. The factor 3 of $p+2$ gives a Type II hit at 59 and a Type I hit at 236. The construction gives arbitrarily large primes in one Mordell class, without imposing the source miss on that progression. Conversely $14401$ survives the four initial filters and has exactly one proper split, using a factor that does not divide $M=(p-1)/4$.

## What is being tested?

Given $p+u=qC$ with $q>1$, take $U=u+jq<p$ with $u,j>0$. Split $C+j=ch$ with $c,h>1$. Try $D=qc$, so $p+U=Dh$. The tests are $4U\mid D+p$ for Type I and $4U\mid D+1$ for Type II.

We can search directly for $1<q<D$ dividing $D$ with $q<U$. Indeed $q$ is coprime to $U$ since $q\mid p+U$ and $p$ is prime. Thus $u=U\bmod q$ is positive and supplies a source. This accounts for all larger choices of the source with the same residue. If any $q$ works then the least prime factor of $D$ works for **some** source. The actual target $D$ remains composite.

## One shared auxiliary index

Call the Type I index $V$ and the Type II index $X$. Suppose

$$
p+D=4kV,\qquad p+X=BY,\qquad B+1=4kX.
$$

Then $p+X+Y=4kXY$. Thus $D\equiv X+Y\pmod{4k}$. When $0<D\le4k$ and $0<X+Y\le4k$, [`rigid`](../ESC/Crossing.lean) forces **both** $D=X+Y$ and $V=XY$. The first bound holds for a Type I divisor because $4k+1=Dt$ with $t\equiv3\pmod4$.

This yields a construction starting with parameters. Choose $X,Y>1$, $D=X+Y$, $D\mid4k+1$, and a proper factor $1<q<D$ with $q\mid X+1$ and $q<X$. Set
$$
p=4kXY-D,\qquad B=4kX-1.
$$
Now $D\mid p+XY$ because $p+D+XY=(4k+1)XY$. Also $q\mid B$ because $B+(X+1)=(4k+1)X$. The preceding target identities all hold by [`paired`](../ESC/Crossing.lean). Both $X$ and $XY$ are $-1$ modulo $q$ since $Y\equiv1\pmod q$. Hence $p\equiv1\pmod q$ and both come from $u=q-1$. In particular an odd factor $q$ here divides $M$.

### A progression and a source miss

Take $X=59$, $Y=4$, $D=63$, $q=3$, $k=173+315n$ with $n\ge0$. Then $4k+1=63(11+20n)$ and
$$
p=163249+297360n,\qquad B=3(13609+24780n).
$$
The progression is reduced, and lies in $289\pmod{840}$. [`progression`](../ESC/Crossing.lean) uses Dirichlet to prove arbitrarily large prime inputs with both `One.UnitHit` and `QuickII`. This result also determines the two divisor witnesses.

At $n=0$ all four offsets $3,7,11,15$ fail. Exhausting the divisors gives

| $U$ | $j$ from $u=2$ | $C+j$ | Type I divisors | Type II divisors |
|---:|---:|---|---:|---:|
| 2 | 0 | 54,417 | none | none |
| 59 | 19 | $13609\cdot4$ | none | 40,827 |
| 236 | 78 | $21\cdot2595$ | 63 | none |

No primality or failure outside this example is inferred from the table. The family always has Type II hits, so it cannot witness complete Type II failure.

## A sharp test at $k=1$

For $p\equiv1\pmod{12}$ prime there is a proper Type II split with $k=1$ **if and only if** $4p+1$ has a prime factor $3\pmod4$ and has at least three prime factors counting multiplicity.

Indeed $4p+1=(4U-1)(4h-1)$, the first factor composite and the second greater than 1. Conversely take a prime $\ell\equiv3\pmod4$ dividing $4p+1$. It exceeds 3 since $p\equiv1\pmod3$. Then $h=(\ell+1)/4>1$ and $D=(4p+1)/\ell$ is composite and $3\pmod4$. Put $U=(D+1)/4$. The least prime factor $q$ of $D$ satisfies $q<U$. For $q=3$ use $D\ge15$, otherwise use $D\ge q^2>4q$. Now $p+U=Dh$ and $U<p$. In particular $4\cdot3529+1=19\cdot743$ gives a Type II hit by the factorization but falls short of a proper split at this $k$.

## Exhaustion and obstruction

Run `python3 scripts/crossing.py` from the repository root. For individual checks, both branches have $D\equiv3\pmod4$ and $D$ composite, so $D\ge15$ and $U\ge4$. Type II gives $p=Dh-U\ge7U-2$. In Type I the [unit identity](One.md) gives $p=tUD-U-D$ with $t\ge3$, hence $p\ge44U-15$. Thus $U\le(p+2)/7$ covers both.

For the batch test, generate Type I from $D,U$ and $t=3,7,\ldots$, and Type II from $k,U$ and $h\ge2$ with $D=4kU-1$. Use the least prime factor to detect a proper split. If requiring $q\mid M$, use $\gcd(D,U+1)$ since $D\mid p+U$ and $q$ is odd. A nontrivial gcd works unless it equals the prime $U+1$. Distinct labels of a hit count only once when testing existence.

* Among 20,513 primes in the six classes below $10^7$, exactly $3529,5569,92401$ have no proper split of either kind. They have completions at offsets 7, 7 and 11 respectively.
* All 1,732 survivors of the four offsets in this range admit a proper split. Requiring $q\mid M$ loses exactly $14401$. There the only $(U,D,q,u)$ is $(43,3611,23,20)$, with $14401+20=23\cdot627$, $628=157\cdot4$ and $3611=4\cdot43\cdot21-1$. Here $23\nmid3600$.
* At $131041$ a single split $U=13$, $D=7\cdot37$ from $u=6$ hits both targets. At $241921$ the earliest split is $U=17$, $D=3\cdot13441$ from $u=2$, Type II only. The first Type I split there has $U=26$, $D=3\cdot29$, again from $u=2$.

The finite counts and the $k=1$ classification are outside Lean. The computations leave open whether every prime surviving the four offsets has a split.

## Source comparison

The December 12, 2026 UTC arXiv and GitHub refresh included [Dahan's composite witness sieve](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex), [Pasky's paired shifts](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/PAIRED_SHIFT_EXTRACTION.md), [AI-assisted fixed-shift Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and the [search notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). Dahan's Type II factor identity underlies the $k=1$ case. The restriction here is simultaneous reuse of $q$ after changing the index. A supplementary OpenAlex query was rate limited.
