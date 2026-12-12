# Independent review of the whole cofactor at 1 and 5

**Verdict, December 12, 2026 UTC.** I found no gap in [Five.md](../Five.md) at SHA-256 prefix `70f456d50d81`. The two classifications are proofs on paper. [Neighbors.lean](../../ESC/Neighbors.lean) supplies the underlying tests. The cutoff applies to the chosen whole cofactor. A miss leaves other choices of divisor and coefficient open.

## Reconstruction and cutoff

From $p+u=2js$ with $s=2k+1$ one has $4(M-jk)=2j-u-1$. Thus $u=1$ gives $r=(j-1)/2$ and $u=5$ gives $r=(j-3)/2$. Since $T\equiv7\pmod{20}$, multiplying by the inverses of 11 and 19 gives $j\equiv17,13\pmod{20}$ respectively. These classes force $j>3$ and $0<2r<j$. At 1, $j\equiv3\pmod4$ forces $j>1$ as required. The additional constraint $j^2\le M$ is equivalent to $j\le k$ here because $0<r<j$.

At 1 two factors $3\bmod4$ are needed counting multiplicity. The independent factor 5 guarantees $5q^2\le2M+1$ for the smaller such prime. The extra case outside these classes is real. For $p=97$ only $j=7$ gives $3\bmod4$ among the divisors of $49$, and $49>24$.

At 5 the four residues outside $H=\langle3\rangle$ are $11,13,17,19$. The quotient group has order two, so the first two outside primes $q,\ell$ exist together. They differ from 3, hence $3q^2\le3q\ell\le2M+3$ and $q\ge11$ gives $q^2\le M$. If $j=q$ misses its residue then $j=3q$ has the right one. A cutoff failure forces $T\le18q^2+1$, so $T/(q\ell)\le18$ by integrality and $q\ge11$. Only 3 and 9 are odd multiples of 3 up to 18 that are units modulo 5.

* For quotient 9, $9q\ell\le18q^2+1$ gives $\ell\le2q$. The residue of $q\ell$ is 3 modulo 20, so $\ell$ itself supplies an index with $\ell^2\le M$.
* For quotient 3, $3q\ell\le18q^2+1$ gives $\ell\le6q$, strictly by parity. The residue of $q\ell$ is 9, forcing the distinct classes 11 and 19. The complete list of possible indices is $3q,3\ell$, both too large. In class 289 the required prime 7 divides $T$ and rules out this factorization.

At $p=3889$, $(j,k,r)=(33,29,15)$ and $(177,5,87)$ both recover $M=972$ and $u=5$. The former gives $2u\mid k+1$, the latter $k$ odd and $u\mid2j+1$. Both violate $j^2\le M$.

## Independent computation

I used trial division to test primality and factor $N,T$, then separately ran the quotient and remainder test at every $1\le j\le\lfloor\sqrt M\rfloor$ for every prime below $10^7$ in the stated classes. The two classifications agreed at every input. The two failure columns for 5 are disjoint. The last column counts all simultaneous failures at 1 and 5.

| $p\bmod840$ | Primes | Fail at 1 | Only $H$ at 5 | Cutoff loss at 5 | Fail at both |
|---:|---:|---:|---:|---:|---:|
| 289 | 3454 | 2065 | 2017 | 0 | 1181 |
| 529 | 3411 | 2057 | 1823 | 41 | 1117 |

Of the 41 cutoff losses, 24 also fail at 1. The smallest cutoff loss is 3889.

[Casafranca, §§1–3](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md#1-background) distinguishes Dahan's column $a=1$ from the row $u=1$. Here the Type II tests lie in that column with two specific coefficients and an additional bound on $j$. [Dahan's sieve](https://arxiv.org/abs/2608.24035) and [Hughes's fixed-offset work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) give context for other ranges of parameters.
