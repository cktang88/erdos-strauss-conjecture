# A third Type II search

[Lean proof](../ESC/TwoShift.lean) · [Two original rows](Transfer.md) · [Open implication](Remaining.md)

For prime $p=4M+1$, let $m,n$ be the first omitted fixed and dual indices, with $n>0$. Choose $W\ge0$ so that

$$ (W+1)(4nm-M-m-n)>n^2. $$

Then `ESC.TwoShift.shortII_iff_threeRows` proves that Type II is possible exactly when at least one of the following tests succeeds.

| Range | Test |
|---|---|
| $1\le j<m$, $j\le M$ | Some $r\mid(M+j)^2$ satisfies $4j-1\mid M+j+r$. |
| $1\le h<n$ | Some $r\mid h^2$ satisfies $4h-1\mid p+4r$. |
| $1\le w\le W$ | Factor $4pw+1=(4h-1)(4k-1)$ with $n\le h\le k$, $w\mid h^2$, $4mw\le h+k+w$. |

Composite divisors must be considered. A hit proves Type II even without the cutoff inequality, by `ThreeRows.shortII`.

## Why two misses constrain the third search

Take a [certificate](../ESC/CrossShift.lean) with denominators $M+j, ph, pk$. Its excess $r$ satisfies $4jh=M+j+h+r$, $r\mid h^2$, and $rk=(M+j)h$. Put $w=h^2/r$. Then

$$ hk=w(M+j),\qquad h+k+w=4jw,\qquad (4h-1)(4k-1)=4pw+1. $$

Either multiplier can go first since $w\mid h+k$ and $w\mid hk$ imply $w\mid k^2$. If both short rows miss, $j\ge m$ and $h,k\ge n$. Expanding $(h-n)(k-n)\ge0$ now gives

$$ w(4nm-M-m-n)\le w(4nj-M-j-n)\le n^2. $$

The strict cutoff forces $w\le W$. Conversely $w\mid h^2$ gives an integral $r=h^2/w$. The identity

$$ 4w(p+4r)=4pw+1+(4h-1)(4h+1) $$

recovers a dual hit since $4w$ is coprime to $4h-1$.

For $m=n$ choose the smallest $n$ with $(4-1/(W+1))n^2-2n>M$. With $W=\lfloor M^{1/4}\rfloor$ this gives $2(n-1)+W=\sqrt M+O(M^{1/4})$ outer indices, compared with $2\lfloor\sqrt{M/3}\rfloor$ in the original residual test. The new row entails factoring integers of size up to $4pW+1$. This comparison counts outer indices only. It gives no time bound for factorization and no proof of a hit for every prime.

## Finite check

Run the following Python from the repository root to measure the first successful index across all three rows. If $i$ is the first index of the original two rows, only $w<i$ could improve it. A smaller multiplier $h<i$ would itself give a dual hit before $i$. There is no need to check $4iw\le h+k+w$ separately. For any factor pair found below, $r=h^2/w$ gives a dual hit, so $j=(M+h+r)/(4h-1)$ is a fixed hit and $j\ge i$. Expanding the factorization gives $(4h-1)(h+k+w)=4w(M+h+r)$, hence $h+k+w=4wj$.

```python
from math import isqrt
from scripts.probe import primes_below, early, first_ii

def triple(p):
    i = first_ii(p)
    for w in range(1, i):
        F = 4*p*w + 1
        for h in range(i, (isqrt(F)+1)//4 + 1):
            if h*h % w == 0 and F % (4*h-1) == 0:
                return w, i, p
    return i, i, p

hits = [triple(p) for p in primes_below(10**7) if not early(p)]
print(len(hits), sum(t < i for t, i, p in hits), max(hits))
```

Among 2,681 residual primes below $10^7$, the extra row improves 2,240 first indices. The largest first index falls from 27 to 15 at $p=1450849$. A second run enumerating **all** divisors $q$ of $4pw+1$ with $q\equiv3\pmod4$ and $16w\mid(q+1)^2$ gave the same histogram. These are finite Python checks. Lean's `early_factors` separately checks the following two hits.

| $p$ | Original first index | $w$ | $4h-1$ | $4k-1$ |
|---|---:|---:|---:|---:|
| 7257721 | 15 | 2 | 111 | 523079 |
| 8803369 | 27 | 4 | 191 | 737455 |

## Source comparison, December 12, 2026 UTC

[Dahan, Theorem 2.1(ii), proof step 1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L259) gives the factorization in the third row with $w=a^2\alpha$, $h=a\alpha u$, $k=a\alpha v$. The local contribution is the explicit cutoff coupling $w$ to **both** other rows, with independently adjustable limits.

The [Hughes Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) constrains prime residues at failed fixed shifts. [Di Vito's depth project](https://github.com/DiVitoTommaso/egyptian-fractions-depth/tree/89321c2fdb7366d00aedf859f7a10a04ab2b51c4) measures the first successful denominator across both types. [The GPU notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_colab_gpu_sieve.ipynb) describes a finite sweep. [Jiang's withdrawn entry](https://arxiv.org/abs/2609.09204v2) discusses dual counting identities and carries an error notice. No external proof or computation is assumed here. The local proof uses only the certificate and transfer identities. Lean 4.36 reports only `propext`, `Classical.choice` and `Quot.sound` for the equivalence and only `propext` for the examples.
