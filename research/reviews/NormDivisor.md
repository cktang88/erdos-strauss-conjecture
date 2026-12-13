# Review of the norm divisor criterion

I recompiled [NormDivisor.lean](../../ESC/NormDivisor.lean) at SHA-256 prefix `913d56c6d9e6`. All six theorems printed only `propext`, `Classical.choice` and `Quot.sound`. The equivalence holds. The two further deductions below are on paper.

## Scope

Put $m=4du$, $B=mu$ and $N=p^2+B$. If $sw=N$ and $s\equiv-p\pmod m$, then $p(w+p)\equiv0\pmod m$. Cancelling requires the coprimality in `complement`. For example $p=3,d=1,u=3,s=9,w=5$ violates the complementary conclusion when that premise is omitted. With $a=(s+p)/m$ and $v=(w+p)/m$, expansion gives
$$mav=p(a+v)+u.$$
Hence $u\mid a+v$ and $pt+1=4dav$ for $t=(a+v)/u$. No ordering of $a,v$ or upper bound on $s$ occurs here. In `Match`, $m<p$ and primality supply coprimality. The forward implication to an opposite pair does not need the character condition.

At [Core](../../ESC/Leaves.lean) with First excluded, [Unitary.iff_opposite](../../ESC/Unitary.lean) preserves this $t$. The normalized pair may swap sides and absorb the square of its gcd into $d$. Conversely `of_hit` uses the ordered pair to get $s<p$ and then $m<p$ from $a\ge2$. It does not assert that every divisor in the target class is small. The final equivalence is quantified over all residual primes. It does not prove existence.

## A restriction on chains of target divisors

Fix positive $d,u$ with $m<p$ under Core and failure of First. Call a divisor of $N$ a target when it is $-p$ modulo $m$. If any target exists, let $s$ be the smallest. Its complement $w=N/s$ is the largest by complementation. Decoding gives $t\equiv3\pmod4$ since $p\equiv1\pmod4$. Equality $s=w$ would give $t\mid2a$ with $\gcd(t,a)=1$, impossible. Thus $a<v$. [Unitary.ordered_root](../../ESC/Unitary.lean) applies to this **unnormalized** pair, yielding
$$t^2\le4da^2<4da^2+1=st.$$
Consequently
$$Bs^2>Bst=(s+p)^2+B=s^2+2ps+sw,\qquad w<(B-1)s.$$
If one target properly divides another, their quotient is $1\bmod m$ and at least $m+1$. Thus **there is no chain of three targets** since $(m+1)^2>B$. For $u=1$ the targets form an antichain since $B=m$. In that case no target or complementary target contains a nontrivial divisor congruent to $1\bmod m$. In particular any prime factor of $N$ equal to $1\bmod m$ excludes a match at these $d,u$ under the two residual premises.

## A size-free sufficient test for safe primes

Let $q=2h+1\ge11$ with $q,h$ prime. Suppose $p>4q$ is prime, $p\equiv1\pmod4$ and $(q/p)=-1$. Use $d=q,u=1$. Among prime factors of $N=p^2+4q$ **with multiplicity**, count only those different from $1\bmod q$. Write $E,O$ for the counts congruent to $1,3\bmod4$ respectively. Then
$$E+\left\lfloor\frac{O-1}{2}\right\rfloor\ge h-1\quad\Longrightarrow\quad \mathrm{Match}(p).$$

Indeed $q\equiv11\pmod{12}$ since $h>3$ and $q$ is prime. Thus $3\mid N$ and $O\ge1$. Every prime $r\mid N$ is odd and coprime to $pq$, so $(r/q)=(-q/r)=1$ by reciprocity and the norm identity. Also $(-p/q)=1$. Work in the order-$h$ subgroup of squares modulo $q$.

Reserve one factor $3$. Each of the $E$ factors gives a choice between $1$ and that factor. Pair off the other $O-1$ factors, ignoring a leftover. For a pair $r,s$ use the alternatives $1,rs$ if $rs\not\equiv1\pmod q$, otherwise use $r,s$. In the latter case $r,s$ are distinct modulo $q$ because the group has odd order and $r\not\equiv1$. Within each choice the two products agree modulo 4. Multiply by the reserved $3$ exactly if needed to make all products $3\bmod4$. Each choice grows the attainable set modulo $q$ by at least one until full, because the ratio of its alternatives generates the prime-order group. After $h-1$ choices a divisor attains $-p$ modulo $q$ and hence modulo $4q$.

For $q=11$ the threshold cannot be decreased uniformly even on the six Mordell classes in this **fixed** test. At $p=141121\equiv1\pmod{840}$, $N=3^5\cdot5\cdot16391059$ gives $(E,O)=(1,6)$. Its divisor residues modulo 44 are $1,3,5,9,15,23,25,27,37$, missing $31=-p\bmod44$. At $p=24481\equiv121\pmod{840}$, $N=3^5\cdot5\cdot103\cdot4789$ gives $(2,6)$. The large divisor $22197015$ pairs with $27$ and decodes to $(a,v,t)=(505034,557,505591)$. Both primes have $(11/p)=-1$. These examples test the local criterion only. No argument forces such a safe prime and factor count for every remaining input.

Combining the two deductions, under Core and failure of First the displayed sufficient count implies that $N$ has at most $4h-2$ prime factors **in total**, counted with multiplicity. In fact every factor lies modulo $4q$ in the subgroup of order $2h$ whose reduction modulo $q$ is a square. A target and its complement each contain at most $2h-1$ factors. Otherwise two of the successive partial products, including the empty product, agree modulo $4q$, contradicting the antichain restriction.
