# Independent review of the norm branch at 11

**Pass.** I replayed [NormEleven.lean](../../ESC/NormEleven.lean) and [ElevenBranch.lean](../../ESC/ElevenBranch.lean), SHA-256 prefixes c712eabf9e74 and b94c3aa5f5a8. The six and five public theorem axiom reports respectively use subsets of propext, Classical.choice and Quot.sound.

## Splitting and factor lists

In NormEleven.split the modulus $q\equiv3\bmod4$ may be composite. For each divisor $r\mid p^2+4q$, the bound $4q<p$ and prime $p$ ensure $\gcd(p,r)=1$. Thus $(-4q/r)=1$ in Jacobi notation. The signs in reciprocity and the factor $-1$ cancel for $r\equiv3\bmod4$ and are both positive for $r\equiv1\bmod4$. The resulting Jacobi symbol 1 implies square membership at the prime 11. It need not imply square membership at arbitrary composite $q$.

The restriction to $p\bmod44\in\{17,13\}$ uses the offset-11 confinement in Core and $(11/p)=-1$. The four allowed lists have union $\{1,2,3,4,5,6,9\}$ modulo 11. Only 2 and 6 in this union are nonsquares. The quotient $R=(p^2+44)/15$ is integral by the six Mordell classes. NormEleven.data passes the actual prime list with multiplicity and the full product residue to [ExceptionLists.exact](../../ESC/ExceptionLists.lean). The latter preserves extra occurrences of 3 or 5, deletes all 1 classes and allows arbitrarily many copies of 23 with odd length on the pure branch. See the [separate list audit](ExceptionLists.md).

## Conditions on the residual input

**Miss** is equivalent to failure only for $d=11,u=1$, under Core and $(11/p)=-1$. It has no blanket implication for NormDivisor.Match. The conversion between $44\mid s+p$ and $s\bmod44=44-p\bmod44$ uses the established nonzero residue of $p$.

For $b=(p+11)/12$, reduction modulo 11 gives $b\equiv p$. If $b=xy$, then $x,y,p$ all lie in a common allowed list modulo 11 by confinement of $pb$. For the lists containing 2 or 6, a product equal to that value inside the corresponding list forces one factor to be 1 and the other to be the product. This gives fixed. It excludes 3, 5 and 19 as divisors of $b$. Together with the Mordell restrictions this yields narrow. I checked these tests on all 185 eligible $q=11$ inputs of the [finite cohort](../SafePrime.md), using their early exclusions only. These inputs are not asserted to satisfy Core.

The two obligations Need 1 and Need 4 both include Core and failure of First. Need 1 excludes the [reciprocal pattern](../../ESC/SmallRoot.lean) and, if 11 is negative, requires Miss. Need 4 does not require the pattern exclusion. Its implication from a negative 11 makes that sign impossible. The reverse direction first handles a negative 11 with a matching divisor, then handles the reciprocal pattern, before passing to the residual cases. The forward direction follows directly from NormDivisor.conjecture_iff. Neither obligation is discharged by this split.

## Paper restrictions linking the three rows

Assume Core and $(11/p)=-1$. Keep $b,R$ above and set $c=(p-11)/10$, $K=(11p+1)/4$. Three further constraints follow.

1. Exactly one prime occurrence in $b$ has residue different from 1 modulo 11. Each such prime has residue $z=p\bmod11$ by fixed. At least one occurs since $b\equiv z$. Two would give a divisor of residue $z^2\notin\{1,z\}$, including when a single prime is repeated.
2. We have $6b-5c=11$, $R=11+8bc$, and $K=33b-30$. The identities use $p\equiv1\bmod5$ from narrow. The integer $b$ is odd since $p\equiv1\bmod8$, coprime to 15 by fixed, and coprime to 11 by its residue. Consequently $\gcd(b,KR)=1$.
3. The common factors of the other rows are determined exactly by
$$
\gcd(K,R)=3^{[p\equiv1\bmod9]}\,71^{[p\equiv58\bmod71]}.
$$
Indeed $121\cdot15R=16K^2-8K+5325$ with $5325=3\cdot5^2\cdot71$, and $5\nmid K$. All these inputs have $3\mid K$ since $p\equiv1\bmod3$. In this class $3\mid R$ precisely when $p\equiv1\bmod9$. Finally $71\mid K$ exactly for $p\equiv58\bmod71$, which also forces $71\mid R$.

If Miss holds and 71 is shared, its residue 27 modulo 44 forces target 31 and normalized list $(9,27)$ or $(3,3,27)$. The divisor $3\cdot71$ of $K$ is 4 modulo 11. Thus when the reciprocal pattern is excluded, **no prime factor of $K$ can have residue 2 or 6 modulo 11** in this case. These deductions require no distributional assumptions and do not establish existence of a target.
