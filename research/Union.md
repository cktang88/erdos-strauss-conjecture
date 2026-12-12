# A supplied prime at a different index

[Lean proof](../ESC/Union.lean) · [Search](../scripts/union.cpp) · [Divisor ratios](Ratio.md) · [Prime supply](GlobalII.md)

For a prime $p$ in the six residual classes, let $d,L$ be its first two prime nonresidues. Use as candidates $d$ and all negative prime factors of
$$
N_j=p+4dj^2,\qquad 0<2j<L.
$$
The proposed union asks if some candidate $q$ admits an $x$ in $p/4<x<p/2$ with $q\mid x$ and
$$
-q\in R_t(px/q),\qquad t=4x-p.
$$
Here $R_t(c)$ consists of ratios of divisors of $c$ modulo $t$. The theorem `Target.complete` turns a hit into a solution. **The union remains open.** A criterion for one form to use a prime from another is exact, but its initial divisor need not exist. The unrestricted search also includes denominators outside this construction.

## A test across two indices

Suppose $z=4dib-1$ divides $N_i$ for some $b>0$ and $0<2i<L$. Write
$$
t=N_i/z,\qquad V=bt-i=(bp+i)/z,\qquad x=diV .
$$
The theorem `coordinates` proves $0<t<p$ and $p+t=4x$. Indeed $z\ge3$ and $4di^2\le(z+1)i<(z+1)p/2$ imply $N_i<zp$. Also $z(bt-i)=bp+i>0$. The resulting Type II completion has denominators
$$
diV,\qquad pdbi,\qquad pdbV.
$$
Thus $d$ divides all three. By the [valuation criterion](Ratio.md), this very completion contributes a target for $d$ exactly when $d\mid iV$. This explains why obtaining a successful divisor of $N_i$ alone can miss the intended target.

**Cross-index equivalence.** Take a supplied prime $q\mid N_j$ with $j\ne i$. At the above $x$ the following are equivalent.
1. The target for $q$ holds, including $q\mid x$.
2. $q\mid V$.
3. $i\equiv4dbj^2\pmod q$.

Indeed $q\ge L$ since $d\nmid N_j$. So $q$ divides neither $d$ nor $i$. It cannot divide $z$ by [disjointness](GlobalII.md), since $i+j<q$. Therefore $q\mid V$ exactly when $bp+i\equiv0\pmod q$, giving the third condition. Conversely if $V=qv$, then $i,v\mid px/q$ and $i+qv=bt$. This proves the target. The theorem `cross` only needs the displayed arithmetic conditions with $q>4$, $d<\min(q,p)$, $i+j<q$, $2i<p$ and positive $d,i,b$. It requires no character computation. The restriction to distinct indices matters because $q\mid z$ can occur at $i=j$.

At $p=67369$ the full search for $d=19$ fails and $L=29$. Take $i=8$, $b=1$, $z=607$. This gives $t=119$, $V=111$ and $x=16872$. Index $j=2$ supplies $q=37$ since $N_2=37\cdot1829$ and $J(37,p)=-1$. The congruence gives $8+37\cdot3=119$. Thus a different index repairs an actual failure of the least nonresidue test.

At $p=5881$ the only qualifying divisor among these forms for $d=11,L=13$ occurs at $i=1,z=395$. Here $V=134$ is coprime to all supplied primes $79,673,6277,439,13,1493$. At $p=3361$ none of the six forms for $d=11,L=13$ has a qualifying divisor. Both primes nevertheless pass the union. These examples rule out forcing it solely via the displayed cross-index equivalence.

## A progression with a prescribed repair

Take every prime $p\equiv26992561\pmod{31388280}$. This class is reduced, so Dirichlet gives infinitely many such primes. Equivalently
$$
p\equiv1\pmod{840},\quad p\equiv2\pmod{11},\quad p\equiv-1\pmod{43\cdot79}.
$$
Hence $d=11$ by reciprocity and $J(79,p)=J(-1,79)=-1$. The index $j=3$ is in range since $L>11$. It supplies 79 because $4\cdot11\cdot3^2-1=395=5\cdot79$. At $i=b=1$ choose $z=43$. Then $V=(p+1)/43$ is divisible by 79 and indivisible by 11. Thus the completion misses for 11 and works for 79. This does not exclude other completions or denominators for 11. The theorem `progression` proves the target at 79 and the completion. The sign and infinitude deductions are on paper.

## Exhaustive search at a fixed prime

Write $x=qm$. The [ratio identity](Ratio.md) asks for $D\mid (pm)^2$ with $D+px\equiv0\pmod t$. Since $m<p$, put $D=p^k r$, $r\mid m^2$, $k=0,1,2$. Using $p\equiv4x\pmod t$ and cancelling units, the three tests reduce respectively to
$$
t\mid r+4x^2,\qquad t\mid r+x,\qquad t\mid 4r+1.
$$
The search stops at the first success. It sieves the inputs and the least factors of $m\le p/22$, generating divisors of $m^2$ one at a time. Only after exhausting all $m$ at $d$ does it factor $N_j$ and try the supplied primes in increasing order. The input bound and the check $L\le1000$ before forming $N_j$ keep the computations within unsigned 64-bit arithmetic. A failed size check aborts the run.

```sh
g++ -std=c++17 -O3 scripts/union.cpp -o /tmp/union
/tmp/union 2200000000
```

The run checked 3,358,062 residual primes below the exclusive bound. The only 13 least-prime failures are below, each with a successful supplied prime. The first successful prime can differ from the one minimizing $x$ in [the earlier scan](Ratio.md). These finite checks are outside Lean.

| $p$ | $d$ | $L$ | $q$ | $x$ |
|---:|---:|---:|---:|---:|
| 3361 | 11 | 13 | 17 | 850 |
| 5881 | 11 | 13 | 13 | 1482 |
| 21841 | 11 | 19 | 19 | 5472 |
| 51769 | 19 | 23 | 41 | 12956 |
| 59929 | 19 | 23 | 29 | 15080 |
| 67369 | 19 | 29 | 29 | 16994 |
| 210961 | 23 | 29 | 37 | 52836 |
| 1083289 | 41 | 43 | 43 | 270900 |
| 10745641 | 29 | 43 | 83 | 2686710 |
| 25970569 | 53 | 59 | 59 | 6492655 |
| 149845081 | 37 | 41 | 83 | 37461303 |
| 250640569 | 43 | 53 | 89 | 63007728 |
| 1001344369 | 61 | 73 | 89 | 250336174 |

## Sources checked December 12, 2026 UTC

[Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) gives the Type II divisors. [Liu](https://doi.org/10.5281/zenodo.24885066), [Newton](https://doi.org/10.5281/zenodo.23760689) and [Kastoris](https://doi.org/10.5281/zenodo.24695010) concern prescribed denominators, nonresidue factors and common divisors. [Bebeshin](https://doi.org/10.5281/zenodo.24618672) studies prescribed patterns at nonresidue offsets. Here $q$ divides $x$ and is coprime to its offset. The [fixed-shift completion archive](https://github.com/linsen69/erdos-straus-type-ii-completion/tree/9819b165a166ec566f5c351a7b01f0fe680a3143), [Hughes's AI-assisted Lean project](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984) and [the finite verification notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) concern other tests. No external proof is imported. The four local public theorems were checked using only `propext`, `Classical.choice` and `Quot.sound`.
