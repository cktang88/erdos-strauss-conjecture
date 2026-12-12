# Subtracting the two neighboring multiples

[Lean proofs](../ESC/Neighbors.lean) · [The two original rules](Remainder.md) · [The four misses](Blind.md)

**A third rule with no factorization.** For a prime $p=4M+1$, choose $j^2\le M$, write $M=jk+r$ with $0<2r<j$, and set $u=2j-4r-1$. Either of these conditions suffices for a solution.

| Branch | Test |
|---|---|
| Type I | $k$ odd and $u\mid 2j+1$ |
| Type II | $2u\mid k+1$ |

All four primes where the earlier combined search failed pass the second test. Lean verifies solutions there and at $16267729$. **Both tests fail at some other primes**, including $944329$. The universal problem of forcing a solution remains open.

## Derivation and scope

Use the two neighboring forms **before** cancelling their respective common factors. The cofactors are

$$
(4j-1)k+4r+1=p-k,\qquad
(4j+1)(k+1)-(4(j-r)-1)=p+k+1.
$$

Each raw linear form is $4j$ times its cofactor. Subtracting the first form from the second and dividing by 2 gives

$$
p+u=2j(2k+1),\qquad u=2j-4r-1.
$$

Thus $u$ is positive and odd. The linear pair $(u,1)$ is outside both original nonzero-remainder rules because those have $u<a$. More generally `Neighbors.solve` allows any divisor $et$ with $e\mid j$ and $t\mid2k+1$. Here use just the full odd cofactor $s=2k+1$.

* Since $u<p$ and $s\mid p+u$, coprimality gives $u\mid s+p$ exactly when $u\mid 2j+1$ by $s+p+u=(2j+1)s$. Divisibility by 4 is equivalent to $k$ odd. This proves `full_iff`.
* The second test is precisely $4u\mid s+1$. The implication to solvability requires no primality assumption. By `blocked`, when $3\mid M$ and `QuickII M` fails it is impossible. In that case the first test would still force a solution if one could prove the required index exists.

There is an inverse on part of the Type I line. Suppose $u>1$ is odd, $p+u=sv$, $v<s<p$ and $4u\mid s+p$. Then $s\equiv3\pmod4$, $v$ is even, and $u\mid v+1$. Equality $v+1=u$ would give $p+s=u(s-1)$, contrary to $s\equiv3\pmod4$. Hence $v>u+1$. Put $j=v/2$, $k=(s-1)/2$. The equation forces $4(M-jk)=2j-u-1$, so $r=M-jk$ satisfies $0<2r<j$. Since $v<s$ we have $j\le k$ and $j^2\le M$. This is `recover`. The restriction $v<s$ matters. The proof gives no universal claim on the other ordering, even coefficients or general pairs.

## Repetitions and actual hits

For $j^2\le M$, two different indices have different quotients and therefore different full cofactors $s$. Indeed if $j<j'$ shared a quotient $k$, then $r<j\le k$ would imply $M< (j+1)k\le j'k$. Lean proves `unique_index`. Different indices may still give the same $u$. Thus the last column counts successful **divisors**, with a success in both branches counted once. It does not count distinct unordered solutions.

| $p$ | Original labels | Distinct original pairs | New labels | Distinct $u$ | Type I | Type II | Union |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16267729 | 4,008 | 3,964 | 1,056 | 547 | 0 | 2 | 2 |
| 878089 | 928 | 908 | 275 | 157 | 0 | 2 | 2 |
| 11052409 | 3,308 | 3,256 | 835 | 447 | 3 | 5 | 7 |
| 23071129 | 4,786 | 4,736 | 1,179 | 630 | 6 | 6 | 8 |
| 87011929 | 9,296 | 9,239 | 2,361 | 1,252 | 3 | 4 | 7 |
| 729242089 | 26,996 | 26,921 | 6,871 | 3,443 | 6 | 8 | 12 |
| 1232993689 | 35,098 | 34,995 | 8,869 | 4,451 | 6 | 9 | 11 |
| 1642843129 | 40,516 | 40,412 | 10,158 | 5,099 | 3 | 6 | 9 |
| 2494340809 | 49,910 | 49,805 | 12,571 | 6,244 | 0 | 5 | 5 |

At $729242089$ the choice $(j,k,r,u)=(37,4927311,15,13)$ gives $26\mid4927312$. At $2494340809$ the choice $(917,680027,443,61)$ gives $122\mid680028$. These are full-cofactor examples. As a separate check of the more general rule, $j=98$ on the latter input gives $u=75$ and $s=491\mid2k+1$. Here $300\mid p+491$ and no divisor of $p+75$ is $-1$ modulo 300. Thus the full cofactor can miss a Type I hit at a particular pair.

The following code reproduces each row from the prime alone, retaining both signs at each eligible original label and dividing by the actual gcd.

```python
from math import gcd, isqrt

def counts(p):
    M = p//4
    pairs, coeff = [], []
    I, II = set(), set()
    for j in range(1, isqrt(M)+1):
        k, r = divmod(M, j)
        if not r:
            continue
        for U, A in ((4*r+1, 4*j-1), (4*(j-r)-1, 4*j+1)):
            g = gcd(U, A)
            pairs.append((U//g, A//g))
        if 2*r >= j:
            continue
        u, s = 2*j-4*r-1, 2*k+1
        assert p+u == 2*j*s
        coeff.append(u)
        if k%2 and (2*j+1)%u == 0:
            I.add(s)
        if (k+1)%(2*u) == 0:
            II.add(s)
    return len(pairs), len(set(pairs)), len(coeff), len(set(coeff)), len(I), len(II), len(I|II)
```

In a separate exploratory scan I replaced the two `remainder` calls in the main loop of [blind.cpp](../scripts/blind.cpp), source SHA-256 prefix `b679af46f3e2`, with the following test.

```cpp
U k=M/j, r=M%j;
if (!r || 2*r>=j) continue;
U u=2*j-4*r-1;
if ((k%2 && (2*j+1)%u==0) || (k+1)%(2*u)==0) {
```

In the ranges $[1,5\cdot10^9)$ and $[5\cdot10^9,8\cdot10^9)$ the new rule handled all 682 and 287 respective misses of the exact-divisor test. The largest first successful index was 7,542 at $3648863689$. These are finite computations. The same factoring-free test alone gives zero hits at $944329$.

## Sources checked December 12, 2026 UTC

The refreshed arXiv and GitHub search included [Dahan's linear tests](https://arxiv.org/abs/2608.24035v2), [Casafranca's analysis of the $a=1$ line](https://github.com/AndyRCC/erdos-straus/blob/2781ded86788aad8fe3acec869699612ca6f476c/note/erdos_straus_note.md), [Pasky's joint factorization memo](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/BRAINSTORM/corr_joint_factorisation.md) and [paired shifts](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/PAIRED_SHIFT_EXTRACTION.md). The broader $a=1$ search allows different divisor orderings and even $u$. The [AI-assisted fixed-shift Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and [covering notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) address different tests. No external code enters the Lean proofs.
