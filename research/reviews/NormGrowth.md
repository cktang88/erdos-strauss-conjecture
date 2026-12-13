# Review of the divisor assembly theorem

I recompiled [NormGrowth.lean](../../ESC/NormGrowth.lean) at SHA-256 prefix `5039c32bfdba`. The axiom checks for `assemble`, `cover` and `opposite` reported only `propext`, `Classical.choice` and `Quot.sound`. I found no gap.

## Scope

* `assemble` needs one choice at each list position. The product of the chosen divisors divides the product of the allocated factors, even when the factors overlap. For the empty list the witness is 1.
* `cover` applies [Toggle](../../ESC/Toggle.lean) in a finite group $G$ of prime order. The excess $\sum_i(|C_i|-1)$ counts choices in $G$. The homomorphism into $\mathbb Z/m$ need not be injective. The conclusion covers the translated image $r(\prod_i b_i)\varphi(G)$, where $b_i$ are the bases. It gives no coverage outside that image. The **whole** product of allocated factors, including $r$, must divide $N$.
* `opposite` needs positive $d,u$, coprimality of $p$ with $m=4du$, the block and growth premises for $N=p^2+4du^2$, and an explicit preimage of $-p$ in that translated image. [NormDivisor.opposite](../../ESC/NormDivisor.lean) then gives an existential reciprocal offset. Neither primality of $p$ nor a sign or size test on $d$ occurs here. The construction of the blocks for every remaining input is open.

## Controls at modulus 44

Let $G=\langle9\rangle=\{1,9,37,25,5\}$ modulo 44 with the inclusion map. At $p=24481$, use $r=3$, factors $5,4789,9,9$, each with base 1 and alternatives 1 and the factor. The four excesses give the threshold 4. The unused cofactor is 103. The preimage $9$ gives $3\cdot9=27\equiv-p\pmod{44}$.

At $p=141121$, using $r=3$ and factors $5,9,9,5$ would attain the target $31\bmod44$ via $3\cdot5^2$. Each allocated factor separately divides $N=3^5\cdot5\cdot16391059$, but the product spends one extra 5. The actual divisor support [misses 31](NormDivisor.md). This tests the joint divisibility premise of `cover`.

## An extra choice in the safe prime test

The following refinement is on paper. Keep the [safe prime assumptions and counts](NormDivisor.md) with $q=2h+1$. Use the order-$h$ group of residues modulo $4q$ equal to 1 modulo 4 and square units modulo $q$. Suppose $O$ is even and two counted odd-class factors $x,y$ satisfy
$$x\not\equiv y\pmod q,\qquad xy\not\equiv1\pmod q.$$
Then $E+O/2\ge h-1$ suffices. Pair these two together. Pair off all remaining odd-class factors as before and use the even-class factors individually. With $r=1$, choose either $1,xy$ or $x,y$ for this distinguished block so the overall product will be $3\bmod4$. Each option has two distinct alternatives. Within each block divide the alternatives by the first to get choices in $G$, taking that first alternative as the base. Since $-p$ and all bases are square units modulo $q$ and the parity class is correct, $-p$ divided by the product of the bases belongs to $G$. Thus the block and preimage hypotheses hold. This saves one unit of excess compared with always reserving 3.

For instance $p=36241\equiv121\pmod{840}$ is prime with $(11/p)=-1$ and $p^2+44=5^3\cdot3\cdot3502427$. Here $(E,O)=(3,2)$. The special pair is $3,3502427$, reducing to $3,27$ modulo 44. Use base 3 and choices $1,9$ in this block. The target is $15\bmod44$, attained by $3\cdot5$. This checks a local test only.
