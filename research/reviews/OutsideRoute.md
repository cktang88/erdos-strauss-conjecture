# Review of the moving cyclotomic factors

**Pass on paper.** The [note](../OutsideRoute.md) at SHA-256 prefix `cd7e41c61074` correctly limits the impossibility to the signed products of whole blocks. In [Pasky's §2, rule X](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/CROSS.md) the two masks use distinct indices within each side, so after cancellation every exponent lies in $\{-1,0,1\}$. One should interpret the ratio by cross multiplication when factors are nonunits at the original modulus. At the stated projected moduli every factor used is invertible. I also confirmed that the [descent report](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/notes/z85/DESCENT.md) gives 133 denominators. I did not replay the external computation.

## An exact criterion also for composite inputs

At $s=3$ and positive even $m$, $n\equiv1\bmod15$, $L\equiv2\bmod15$, $x=2L$, and $A=nx\equiv4\bmod15$. **A solution containing $x$ exists exactly when a prime factor of $nL$ has negative Jacobi symbol modulo 15.** This extends the statement for prime inputs in the note.

Indeed the same table works for divisors of $A$, replacing $2L/q$ by $A/q$ in class $-4$. In class $-8$ the divisor $2q$ is available since $A$ is even and $q$ is odd. For $B=(D+E)/15$, the terms $1/(BA/D)+1/(BA/E)$ sum to $15/A=4/n-1/x$. If all prime factors of $nL$ have positive sign, every divisor of $A^2$ belongs to the subgroup $\{1,2,4,8\}$ modulo 15. The required equality $(15y-A)(15z-A)=A^2$ has both factors positive and congruent to $-4$, a contradiction.

For example, $m=2$ gives $n=121$ and $q=11$ in class $-4$. Taking $D=374$, $E=1$ gives denominators $34,275,102850$. Also $641$ is prime and $2^{32}+1=641\cdot6700417$, verifying the other displayed progression. For prime $n$ the extension reduces to the criterion on $L$ alone.

## Independent verification of the obstruction

The cases $4\mid h$, $6\mid h$, $14\mid h$ cover the seven stated shifts. For $4\mid h$ the order of 2 modulo 15 is 4 and $4\mid r$, giving the claimed induction. For $\ell=3,7$ every residue prime of $4^\ell-1$ sees $X$ of odd order dividing $\ell$. The value $X^d$ is never $-1$ at those primes.

I generated $H$ independently by multiplying the cyclic subgroups of each generator. The orders were 6 and 1764 respectively. Here are explicit additive characters to certify the obstruction even without those counts. All values are modulo 6. Use discrete logarithms with the indicated bases in each coordinate.

| Modulus | Coordinates | Primitive roots | Weights |
|---|---|---|---|
| 63 | 9, 7 | 2, 3 | 4, 1 |
| 16383 | 3, 43, 127 | 2, 3, 3 | 3, 1, 1 |

Every weight times its coordinate group order is divisible by 6. Take the weighted sum of the logs. For inputs $2,-1,1+4,1+4^2,\ldots,1+4^{\ell-1}$ the tuples are respectively

* $(1,2),(3,3),(5,5),(3,1)$ modulo 63,
* $(1,27,72),(1,21,63),(1,25,87),(1,38,38),(1,15,55),(1,21,1),(1,14,2),(1,13,69)$ modulo 16383.

Thus the values start with 0 and 3 and then are all 1. The character vanishes on $H$ and sends 5 to 1. Since $X=4^{r/2}$ with $\ell\nmid r/2$, the character of $1+X^d$ is 1 when $\ell\nmid d$ and 0 otherwise. The divisor product identity now gives values $1,-1$ at $F_1,F_\ell$ and zero elsewhere by induction. The signed product has value between $-2$ and 2 modulo 6, excluding 3. This argument leaves individual prime factors and other constructions available.
