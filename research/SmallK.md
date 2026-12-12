# Negative divisors at the first four reciprocal offsets

[Lean proofs](../ESC/SmallK.lean) · [The two rows](../ESC/Negative.lean) · [Unit quotient](One.md)

Let $p$ be a prime in the six Mordell classes, so $p\equiv1\pmod{24}$. Put $K_t=(pt+1)/4$, $X_t=(p+t)/4$ and call a prime negative if its Legendre symbol at $p$ is $-1$.

**If the unit quotient fails, $K_3,K_7,K_{15}$ have no negative prime factors. At 11, if the full reciprocal row also fails, the only possible negative factors are one prime each in classes 2 and 6 modulo 11.** All other prime factors in that case must be 1 modulo 11 after removing one 3. For $p\equiv4\pmod5$ this exception is impossible. Under simultaneous failure of the short Type II search and unit quotient, every divisor of both $X_{11}$ and $K_{11}$ then has positive character.

## Reciprocal restrictions

For any $q\mid K_t$, the identity $pt\equiv-1\pmod{4q}$ gives $J(q,pt)=1$ by [the negative-one lemma](../ESC/SieveDepth.lean). Thus $J(q,p)=J(q,t)$. A divisor of $K_t$ equal to $-1$ modulo $t$ gives a unit quotient via the third row of [One](../ESC/One.lean).

Factor out $b$ as in the table, writing $K_t=bW$. Each $b$ divides $K_t$ since $p\equiv1\pmod{24}$. If $W=qw$, then $q,bq,w,bw$ are divisors to check. Deleting $-1$ from all four and using $4bqw\equiv1\pmod t$ gives the allowed residues below.

| $t$ | $b$ | $W\bmod t$ | Allowed residues of any $q\mid W$ |
|---:|---:|---:|---|
| 3 | 1 | 1 | 1 |
| 7 | 2 | 1 | 1, 2, 4 |
| 11 | 3 | 1 | 1, 2, 3, 4, 5, 6, 9 |
| 15 | 2 | 2 | 1, 2, 4, 8 |

The four checks are sufficient to test this unit row when applied to every divisor $q$ of $W$, because $b$ is 1 or prime. Every negative prime is at least 11 and thus divides $W$ if it divides $K_t$. The only negative table entries occur in the row at 11, namely 2 and 6. These deductions are formalized in `reciprocal_sign` and `exceptional` with the finite calculation in `small_mod`.

## The two forms at 11

Write
$$
Y=\frac{p+11}{12},\qquad W=\frac{11p+1}{12}=11Y-10.
$$
Both are units modulo 11. If `QuickII (p/4)` fails, divisors of $Y$ also avoid 7, 8 and 10 modulo 11. Indeed for $d\mid Y$ in those classes the pairs $(3d,1),(d,3),(d,1)$ respectively are opposite divisors of $X_{11}=3Y$. Given such a pair $u,v$, the divisor $uX_{11}/v$ of $X_{11}^2$ supplies the fixed Type II row. Index 3 lies inside the cutoff since $p\ge121$.

When $p\equiv4\pmod5$ both $Y,W$ are multiples of 5. For either one write it as $5C$. For every $d\mid C$ the classes 2 and 6 now fail too, since $5d$ would be 10 or 8. The residues left are the squares $1,3,4,5,9$ and multiplying by any divisor of 15 preserves this list. This proves the joint restriction on $X_{11},K_{11}$ in `joint` and `joint_five`. On the fixed row use [sign_flip_modulus](../ESC/Remaining.lean) for $4q\mid p+11$ to transfer the sign. In particular $p\equiv Y\pmod{11}$ must be a square. This applies to the three classes 169, 289 and 529 modulo 840.

## Exact exceptional patterns at 11

Here count prime factors with multiplicity, recording their residues modulo 11 and dropping every 1. Suppose $W$ has a negative factor but its unit row misses. Its entire recorded multiset must be one of
$$
\{2,6\},\quad \{2,2,3\},\quad \{6,6,4\},\quad \{2,2,6,6\}.
$$
Indeed a 2 excludes 4, 5 and 9 by multiplication, while a 6 excludes 3, 5 and 9. Three copies of 2 or 6 give 8 or 7. When both occur, $W\equiv1$ forces equal counts. With only 2 among the negatives there must be exactly two copies by the sign, and only 3 is left as a possible positive class. Two copies of 3 would give the excluded 9 in combination with 2, so exactly one is needed. Similarly two copies of 6 require one 4. Conversely every listed multiset has all divisor residues in the allowed list, hence fails this unit row.

**Three of these patterns already give a solution.** For $qb\mid W$ with $(q,b)\equiv(2,3)$ or $(6,4)$ modulo 11, use the opposite factors $(q,3b)$ or $(3q,b)$ in $K_{11}$. This includes the four-negative case by taking $b$ to be the product of two factors of class 2. The second [window](../ESC/Windows.lean) applies. The same patterns in $Y$ give a fixed Type II hit. Lean proves both constructions in `repair_eleven`. For the remaining multiset $\{2,6\}$ the divisor residues of $3W$ lie in $\{1,2,3,6,7\}$ modulo 11, with no opposite pair. When all factors are positive there is likewise no opposite pair, as $-1$ is a nonsquare. Thus this classifies the negative exception to the full reciprocal test at 11. The multiset classification is on paper.

## Local controls

Each prime below passes the six-class filter and has no opposite pair among divisors of $X_t$, no $g\mid X_t$ with $t\mid4g+1$, and no $v\mid K_t$ with $t\mid v+1$, for $t=3,7,11,15$. These are tests only at those four indices. In particular they do not say that the complete unit or Type II search fails.

| $p$ | Factorization of $W$ | Recorded residues |
|---:|---|---|
| 107881 | $13\cdot7607$ | 2, 6 |
| 1248241 | $3\cdot13\cdot29339$ | 2, 2, 3 |
| 3735601 | $59\cdot127\cdot457$ | 6, 6, 4 |
| 134144641 | $13^2\cdot853^2$ | 2, 2, 6, 6 |

These checks can be reproduced by enumerating the divisors of each $X_t,K_t$ in complementary pairs up to the square root. For context I refreshed [Elsholtz–Tao](https://arxiv.org/abs/1107.1010v6), [Dahan](https://arxiv.org/abs/2611.08717), [Pasky's archive](https://github.com/pasky/erdos-straus/tree/47629cb612e0859e19aa919e531e8149d5bf2e87), the GitHub Lean search and [the notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) on December 12, 2026 UTC. The restrictions concern the two indicated forms at fixed offsets. They do not force a negative factor there.
