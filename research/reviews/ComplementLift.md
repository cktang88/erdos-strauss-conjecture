# Independent review of inverse lifts and scan cost

December 12, 2026 UTC. I rebuilt [ComplementLift.lean](../../ESC/ComplementLift.lean) at SHA-256 prefix `80791b6b0d6c`. The three public theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. I checked the [analysis](../ComplementLift.md) at `52a9152ae6e7` and the lift and table implementations in [inverse_probe.py](../../scripts/inverse_probe.py) at `b6baaee0a464`. The operation bounds and the batching improvement below are paper arguments.

## Equivalence and partition

Suppose $z\mid4gc+1$ and $g=ad>0$. Then $c,d,g$ are units modulo $z$. Because $c^{-1}\equiv-4g$, the conditions $a\equiv c$ and $d\equiv-4g^2$ are equivalent. Requiring $d(c+z)\le g$ enforces $a\ge c+z$ and excludes zero or negative lifts. In the inverse data, $c<z$ makes $22c<11a\le g$ automatic. This relies on the specified lift condition $11a\le g$. It is not a restriction on the separate direct test $c\mid g$.

With $H=\lfloor\sqrt g\rfloor$, the first loop tests $11\le d\le H$ subject to the extra cap and congruence. The second takes $a=c+kz$ for $k\ge1$ up to $\lfloor g/\max(11,H+1)\rfloor$. For divisors of $g$, that upper bound enforces exactly $d>H$ and $d\ge11$. Since $g<(H+1)^2$, this second loop also stops at or before $H$. This handles perfect squares without duplication and $H<11$ without losing any pairs. If $z^2\ge g$ the complete interval for $d$ lies in $[1,z]$, giving at most one candidate before testing divisibility.

## Arithmetic work

For prime $p\equiv1\pmod4$ and $1\le g\le G\le p/2$, $r,t$ are both 3 modulo 4, so $c>0$. In particular the direct remainder test is safe on this domain. Each step $z=r,t$ costs at most two initial divisibility tests plus $2\sqrt G/z$ further tests. At fixed $z$, each $r$ occurrence gives a distinct divisor $4g$ of $p+z$, and each $t$ occurrence a distinct divisor $4g$ of $pz+1$. Counting both separately handles $r=t$. The arguments are $O(p^2)$, so the elementary divisor bound with exponent $\varepsilon/4$ and $\sum_{z<4G}1/z=O(\log p)$ give $O_\varepsilon(\sqrt G\,p^\varepsilon)$ further tests in total. Adding initial tests costs $O(G)$. This bounds arithmetic operations with constant-cost division and multiplication on $O(\log p)$-bit integers. One can maintain $H$ by testing the next square at each increment of $g$.

The inverse recurrence follows from $p=Qg+b$, where $0<b<g$ for $1<g<p$. Modulo $p$, $g(-Q b^{-1})=1$. From $h=(4g)^{-1}\bmod p$ in $[1,p-1]$, the integer $t=(4gh-1)/p$ lies strictly between 0 and $4g$ and satisfies $(-p)t\equiv1\pmod{4g}$. Here $4^{-1}=(3p+1)/4$ since $p\equiv1\pmod4$.

## Reducing working storage

The recurrence permits an $O(G)$-word table. A [standard batch inversion](https://cp-algorithms.com/algebra/module-inverse.html#finding-the-modular-inverse-for-array-of-numbers-modulo-m) reduces the full scan to **$O(p)$ arithmetic operations and $O(\log p)$ words**, or $O((\log p)^2)$ bits of working storage. Use batches of $B=\lceil\log_2 p\rceil$ successive $g$ values. Compute the prefix products modulo $p$, then invert the total using Fermat's theorem by repeated squaring. Every product is a unit. In the backward pass the running inverse is that of the product through position $j$. Multiplying by the prefix before $j$ gives the inverse of the current entry. Multiplication by the entry then updates the running inverse for $j-1$. Overwrite prefixes in place and read the batch forward.

```python
def inverses(p, G):
    B = p.bit_length()
    for lo in range(1, G+1, B):
        hi = min(G, lo+B-1)
        prefix = [1]
        for g in range(lo, hi+1):
            prefix.append(prefix[-1]*g % p)
        inv = pow(prefix.pop(), p-2, p)
        for j in range(hi-lo, -1, -1):
            prefix[j] = prefix[j]*inv % p
            inv = inv*(lo+j) % p
        assert inv == 1
        yield from prefix
```

There are $\lceil G/B\rceil$ batches, so inverse generation costs $O(G+\log p)$ arithmetic operations. With $G=\lfloor p/2\rfloor$ and $\varepsilon=1/4$ the other loops keep the total linear in the numerical value of $p$. This storage bound assumes streamed rows and no retained list of all hits. It concerns the inverse scan alone.

## Independent computation

I generated the six prime classes below $10^8$ using [probe.py](../../scripts/probe.py), rejected offsets $t=3,7,11,15$ by the two tests on divisors of $((p+t)/4)^2$, and independently scanned until the first successful $g$. At every visited modulus I compared $t$ against Python's `pow(r, -1, 4*g)`. Separate runs with the recurrence and the batch generator above agreed exactly.

| Count | Both runs |
|---|---:|
| Prime inputs | 11,250 |
| Moduli visited | 1,559,017 |
| First hit by direct test | 11,232 |
| Direct misses with $22c<g$ | 29,179 |
| Divisibility tests on $d$ | 4,519 |
| Divisibility tests on $a$ | 8,665 |
| First hit in the $d$ loop | 17 |
| First hit in the $a$ loop | 1 |

These are first-hit counts for the stated order of tests. The sample assumes no complete Type II failure. The review supports the exact inverse decision procedure on its specified domain and gives no general existence proof.

For context I refreshed [Elsholtz–Tao](https://arxiv.org/abs/1107.1010), [Liu's record](https://doi.org/10.5281/zenodo.24885066), [Dahan's source](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex), the public GitHub Lean repository search, and the [modular inverse recurrence](https://cp-algorithms.com/algebra/module-inverse.html#finding-the-modular-inverse-for-prime-moduli-using-euclidean-division). The bound uses only the elementary divisor estimate proved in the note.
