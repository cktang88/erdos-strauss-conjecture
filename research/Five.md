# Exactly when the whole cofactor fails at 1 and 5

[Neighboring multiples](Neighbors.md) · [Lean criterion](../ESC/Neighbors.lean)

Let $p=4M+1$ be prime with $p\equiv289$ or $529\pmod{840}$. Thus $p\equiv1\pmod{24}$ and $p\equiv9\pmod{40}$. Define

$$N=(p+1)/2=2M+1,\qquad T=(p+5)/2=2M+3.$$

A hit below means a success in either branch of the [whole-cofactor test](Neighbors.md) at the stated $u$. It requires $M=jk+r$, $0<2r<j$, $j^2\le M$, $u=2j-4r-1$ and $s=2k+1$. The two targets are $4u\mid s+p$ and $4u\mid s+1$.

* At **$u=1$**, failure is equivalent to every prime factor of $N$ being $1\pmod4$.
* At **$u=5$**, failure is equivalent to either of the following conditions.
  1. Every prime factor of $T$ lies in $H=\{1,3,7,9\}\pmod{20}$.
  2. $T=3q\ell$ for primes $q\le\ell<6q$ with $\{q\bmod20,\ell\bmod20\}=\{11,19\}$.

Only the second condition at 5 depends on the cutoff $j^2\le M$. It cannot arise in the class $289$ because there $7\mid T$. These statements are elementary consequences of the neighboring factorization. The classifications themselves are proved here on paper. The full test still allows other $u$.

## The two divisor tests

The identity $p+u=2js$ gives $js=N$ or $T$. Conversely take a factorization $js=N$ or $T$ satisfying the relevant residues below. Both factors are odd. Set $k=(s-1)/2$ and $r=(j-1)/2$ for $N$ or $r=(j-3)/2$ for $T$. Then $M=jk+r$, and the listed classes of $j$ ensure $0<2r<j$.

| $u$ | Required $s$ | Equivalent $j$ |
|---:|---|---|
| 1 | $3\pmod4$ in both branches | $3\pmod4$ |
| 5 | $11\pmod{20}$ for Type I | $17\pmod{20}$ |
| 5 | $19\pmod{20}$ for Type II | $13\pmod{20}$ |

Indeed $N\equiv1\pmod4$, $T\equiv7\pmod{20}$ and $p\equiv9\pmod{20}$. All residues in the table are units.

## Proof at 1

If $N$ has any prime factors $3\pmod4$, it has an even number of them counting multiplicity. For the least such prime $q$, we have $5q^2\le N$ since $5\mid N$. Hence $q^2\le M$ and $j=q$ works. In the absence of such primes every divisor is $1\pmod4$.

The factor 5 matters for the cutoff. More generally for $p\equiv1\pmod8$, if all primes $3\pmod4$ in $N$ exceed $\sqrt M$ and there is at least one, two of them already have product greater than $M$. Since $N=2M+1$ is odd, they exhaust the factorization. This gives precisely the additional failure case $N=q\ell$ with $q\le\ell<2q$ both primes $3\pmod4$. For example $p=97$ gives $N=7^2$.

## Proof at 5

The set $H$ is a subgroup of index two in the units modulo 20. It contains $T\bmod20$. If all prime factors are in $H$, so are all divisors, excluding the two targets even without a cutoff.

Otherwise take the two smallest prime factors $q\le\ell$ outside $H$, counting multiplicity. They exist by the index-two property. Since $3\mid T$, we have $3q\ell\le T$ and $q^2\le M$. If $q\equiv13,17\pmod{20}$, take $j=q$. In the remaining cases $q\equiv11,19\pmod{20}$, so $j=3q$ gives the required residue. Failure therefore forces

$$M<9q^2,\qquad T\le18q^2+1.$$

The integer $T/(q\ell)$ is odd, divisible by 3, coprime to 5 and at most 18. Only 3 and 9 remain.

* If it is 9 then $q\ell\equiv3\pmod{20}$, forcing $\ell\equiv13,17\pmod{20}$. The upper bound on $T$ gives $\ell\le2q$. Thus $\ell^2\le4q^2\le(9q^2-3)/2\le M$ and $j=\ell$ works.
* If it is 3 then $q\ell\equiv9\pmod{20}$, forcing one prime in each of the classes 11 and 19. Also $\ell<6q$ since $\ell$ is odd. Conversely under these conditions the only divisors in the two required classes are $3q$ and $3\ell$. Both exceed $\sqrt M$ because $M=(3q\ell-3)/2<9q^2$.

The second case really occurs. The prime $3889\equiv529\pmod{840}$ has $M=972$, $N=5\cdot389$, $T=3\cdot11\cdot59$. The only eligible indices before the cutoff are 33 and 177, both above $\lfloor\sqrt M\rfloor=31$. The corresponding $s$ are 59 and 11, giving Type II and Type I respectively. So unrestricted linear divisors at 5 can succeed in both branches even as the restricted tests at 1 and 5 both fail.

## Comparison

On December 12, 2026 UTC I refreshed the arXiv and GitHub search, including [Casafranca's unrestricted line](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md), [fixed-shift Lean work](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and an [experimental notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). The distinction here is the precise effect of the bound on $j$ for two odd coefficients.
