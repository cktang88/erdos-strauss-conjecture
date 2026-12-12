# Review of prime factors across a block

**December 12, 2026 UTC.** I found no gap in [Blocks.lean](../../ESC/Blocks.lean) or [the note](../Blocks.md), SHA-256 prefixes `5f906da7103d` and `ad3893d5671c`. I elaborated the module under Lean 4.36.0 and checked all four public theorem declarations. Their only axioms were `propext`, `Classical.choice` and `Quot.sound`.

## The count and the construction

For $1\le j\le H$ write $x=M+j$ and $t=4j-1$. The index in the Lean finset is $j-1$. The hypotheses imply $0<x<p$ and $J(x,p)=J(t,p)=1$. A nonresidue prime supplied by the character test can occur twice in $x$. Removing a single copy leaves character $-1$, forcing a second negative occurrence. This justifies counting multiplicity. The product over the block is $H!\binom{M+H}{H}$ and no factor of $H!$ contributes. The induction includes $H=0$ with both sides zero. The resulting inequality is an upper bound on the number of successes.

In the construction, the initial progression keeps a single $s\mid p+1$ with $4\mid s+1$, so solvability is preserved. Each new prime $q$ exceeds both the current modulus and the offset. The extra residue $-t\pmod q$ is a unit. Choosing the next prime after enlarging the modulus avoids repeats, including between different denominators. The sign calculation uses $p\equiv1\pmod4$, $t\equiv3\pmod4$ and odd $q$, giving $J(q,p)=J(-t,q)=J(q,t)=1$. Composite offsets are allowed.

Deleting a selected prime once need not remove every copy. The proof of `delete_neutral` splits divisors across a product by distributing prime exponents, so it requires no coprimality between the deleted product and the cofactor. Distinctness of the selected primes ensures their product divides the original number. All residues are preserved even if other copies remain.

## Stronger consequence of the same progression

The following argument uses the congruence inside the proof of `rich_blocks`. The theorem statement itself retains only some consequences of that congruence. This paragraph is an informal deduction.

For the constructed primes, **every successful divisor of $x^2$ in either branch must contain an unselected prime above $4H+B$**. Set $R=4H+B$. Since $p\equiv1\pmod{840R!}$, $R!\mid M$. For a prime $q\le R$ not dividing $j$ we have $q\nmid x$. If $q\mid j$, both $j$ and $2j$ occur as distinct terms in $R!$, so $v_q(M)\ge2v_q(j)>v_q(j)$ and $v_q(x)=v_q(j)$. Thus the part of any divisor of $x^2$ supported on primes up to $R$ divides $j^2$.

If all larger primes used by that divisor belong to the selected set at $j$, cancel their powers modulo $t$ since each is $1$ there. The remaining divisor $d$ divides $j^2$. Because $t\mid M$ and $4j\equiv1\pmod t$, either success congruence gives $t\mid 4d+1$. This would be a dual hit at $M=0$. [Transfer](../../ESC/Transfer.lean), `dual_to_fixed`, would yield a positive index at most zero. This contradiction combines [Newton, Theorem 5.3](https://doi.org/10.5281/zenodo.23760689) on smooth divisors with the new removable large factors. It places no restriction on how many other large prime factors occur or whether any such divisor succeeds.

## Independent numerical checks

I used trial division, Euler's criterion for each prime factor, and subtraction of the prime exponents of $H!$ from those of the block product. For the supports I enumerated all divisors of $x$ in complementary pairs and reduced both $d$ and $pd$ modulo $t$.

| $p$ | $H$ | Negative prime occurrences in the binomial coefficient | Successful offsets |
|---:|---:|---|---|
| 97 | 1 | 5, 5 | 3 |
| 131041 | 4 | none | none |
| 141241 | 4 | 79, 149 | none |
| 636721 | 2 | 11, 29, 19, 59 | 3, 7 |

At $131041$ the binomial coefficient factors as $181^2\cdot16381\cdot67\cdot163\cdot8191$. Deleting the four specified primes leaves supports $\{1\},\{1,2\},\{1,3,4,5,9\},\{1,2,4\}$ for $px$. I also recovered the four supports at $141241$ in the note. The additional prime $636721$ shows sharpness with two distinct successful denominators. Their factorizations are $11\cdot29\cdot499$ and $2\cdot19\cdot59\cdot71$. Both include a removable prime, respectively 499 and 71.

The refreshed [Hughes involution lemma](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) concerns the support of prime residues at one failed shift. [Pasky's short-block note](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/bsG_short_block.md) tests another divisor condition. Neither result controls the unselected factors in this progression.
