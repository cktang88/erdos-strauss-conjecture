# Review of the two remainder searches

December 12, 2026 UTC. [Lean proofs](../../ESC/Remainder.lean) · [Search](../../scripts/remainder_probe.py) · [Earlier 42 misses](Complementary.md)

I verified both sufficient tests, all five Lean declarations and the recovery of the 42 earlier misses. The pair-generation rules omit some valid short pairs. Completeness for prime inputs still needs proof.

## Factor identities and positivity

Write $p=4M+1$. In the lower case $M=jk+r$, $ag=4j-1$ and $ug=4r+1$ give $a(4r+1)+u=4ju$. Therefore $ap+u=4j(ak+u)$. In the upper case $M+r=jk$, $ag=4j+1$ and $ug=4r-1$ give $ap+u+4ju=4jak$. The latter equality forces $ak>u$ since $a,u>0$ and forces $j>0$ as well. Thus natural-number subtraction in `upper_factor` loses nothing. The Lean forms use addition for the relations involving $-1$, so neither $ag$ nor $ug$ can vanish.

In either case $e\mid j$ and $t\mid ak\pm u$ imply $et\mid ap+u$, including when the factors overlap. Since $ap+u>0$, the product $et$ is positive. Each congruence gives a solution by [the linear construction](../../ESC/TypeII.lean). This direction needs no primality or coprimality. I checked Lean 4.36.0 on `factor`, `solve`, `upper_factor`, `upper_solve` and `example_16267729`. Each printed only `propext`, `Classical.choice` and `Quot.sound`.

At $p=16267729$, $j=11$ gives $(u,a,s)=(5,43,94631)$, $v=(ap+u)/s=7392$ and $d=(p+s)/(4ua)=19026$. The constructed denominators $(703200960,98379550788450624,4090590)$ satisfy the cleared equation. Also $22ua=4730<p$ and $M\bmod ua=207$. The index 1903 repeats the very same triple.

## Which pairs can these rules generate?

Here take the actual Euclidean remainders $0<r<j$ and maximal common factor $g$. The generated pairs are coprime and satisfy $u<a$ and $4\mid u+a$ by the two raw numerators and oddness of $g$. For any such positive pair put $F=(ap+u)/4$. An exact additional condition for generating it is

$$\exists j\mid F,\qquad 1\le j\le\sqrt M,\qquad j\nmid M,\qquad 4j\equiv 1\ \text{or}\ -1\pmod a.$$

Necessity follows from the identities. Conversely $a,u$ are odd, and $a$ is coprime to $j$. Write $B=(a+u)/4$, so $F=aM+B$.

* If $4j\equiv1\pmod a$, put $g=(4j-1)/a$ and $r=(ug-1)/4$. This is an integer with $0\le r<j$, and $ar=uj-B$ gives $M\equiv r\pmod j$.
* If $4j\equiv-1\pmod a$, put $g=(4j+1)/a$ and $r=(ug+1)/4$. This is an integer with $0<r\le j$, and $ar=uj+B$ gives $M\equiv-r\pmod j$.

The endpoint remainders are excluded by $j\nmid M$. Coprimality of $u,a$ recovers exactly the chosen gcd. Every odd divisor of $ap+u$ then factors as $et$ in the required manner by splitting its prime exponents.

For example $p=23071129$ admits the short pair $(u,a,s)=(1,15,275531)$ with $s\mid F=86516734$, $60\mid s+p$ and $M\bmod15=12$. The only divisors of $F$ through $\sqrt M$ are $1,2,157,314$. None meets the extra condition. A different pair works below. Thus losing a particular witness need not lose the input.

## Independent numerical checks

I took the 42 distinct earlier misses as inputs, checked primality by trial division, and ran the full lower scan without early termination. For each $(p,j)$ I formed the odd part $v$ of $(ap+u)/4$ directly. I enumerated divisors of $\gcd(v,j)$ and $v/\gcd(v,j)$ from prime powers and deduplicated their products. This checks every possible odd $s$ once per index. I compared the recorded hits and their earliest indices with the resulting lists.

Across 127164 eligible lower indices there were 4139506 odd divisor tests, with 131 passes for $s+p$ and 75 for $s+1$, counted by branch. Exactly 38 inputs passed. The remaining four gave 9159 eligible upper indices, 288860 tests and the following first hits.

| $p$ | $j$ | $k$ | $r$ | $g$ | $(u,a)$ | $(e,t)$ | Divisible by $4ua$ |
|---:|---:|---:|---:|---:|---|---|---|
| 878089 | 131 | 1676 | 34 | 15 | $(9,35)$ | $(131,1)$ | $s+p$ |
| 11052409 | 71 | 38917 | 5 | 19 | $(1,15)$ | $(71,1)$ | $s+p$ |
| 23071129 | 11 | 524344 | 2 | 1 | $(7,45)$ | $(11,229)$ | $s+1$ |
| 87011929 | 23 | 945782 | 4 | 3 | $(5,31)$ | $(1,24291)$ | $s+p$ |

The 42-input computation and the inverse criterion above are outside Lean. The original sample selection is reviewed [separately](Complementary.md).

## Source check

I refreshed arXiv and GitHub searches and checked [Dahan, Theorems 3.9 and 3.14](https://arxiv.org/pdf/2608.24035v2) against the two target residues, along with the [source repository at 4f95205](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/tree/4f95205fcdc13e2dfe03601e460ffb5ef816584e). Those criteria range over general pairs. They supply no justification for imposing the extra divisor $j$ universally.
