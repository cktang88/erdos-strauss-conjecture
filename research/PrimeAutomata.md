# Even a promised prime defeats exact finite-state row decisions

**Paper result, relative to two published or preprint theorems below.** Let $t>0$ be fixed, $t\equiv3\pmod4$. Fix any prime $R>\max(7,t)$ with $R\equiv3\pmod4$. Consider the promise
$$
p>R\text{ prime},\qquad p\bmod840\in\{1,121,169,289,361,529\},\qquad p\equiv-4\pmod R.
$$
Write $x_j=(p+j)/4$. Every promised input has a solution using $x_R$. Yet in **every integer base** $k\ge2$, no deterministic finite automaton reading the digits of $p$ can decide whether a solution uses $x_t$, even allowing arbitrary answers off the promise. The same holds for deciding the central Type II test alone, or equivalently for this latter test in the digits of $x_t$. In particular the impossibility at $t=107$ holds under a prime-input promise. Taking $t=3,R=11$, even on the subpromise $p\equiv1\pmod{840}$, no such device can distinguish whether the smallest achievable denominator equals $(p+3)/4$.

This concerns exact classification, including choosing the earlier successful member of a given pair. It leaves open selection of **any** solution, and even a constant selector of $R$ works on this particular promise.

## Two arithmetic facts

For $j\in\{t,R\}$ and $x=x_j$, the equation $4/p=1/x+1/y+1/z$ is equivalent to
$$
(jy-px)(jz-px)=(px)^2.
$$
Both factors are positive for a solution. A central witness is $D\mid x^2$, $D\equiv-x\bmod j$. It gives $y=p(x+D)/j$, $z=p(x+x^2/D)/j$, since $x$ is a unit mod $j$. At $j=R$ choose $D=1$ because $x_R\equiv-1\bmod R$.

At $j=t$ a miss of the central test has zero relative density among all primes, counting only promised inputs as misses. Indeed each prime $r\equiv-1\bmod t$ dividing $x_t$ gives $D=x_t r$. For any finite set of such odd primes $r$ coprime to $t$, avoidance implies $p\not\equiv-t\bmod r$ for each. By the prime number theorem in fixed arithmetic progressions, the upper relative density is at most $\prod_r(1-1/(r-1))$, which tends to zero by divergence of the reciprocal sum in the reduced progression. Full-row misses are a subset.

**Nevertheless at least $\gg_{t,R} X/(\log X)^{3/2}$ promised primes $p\le X$ miss the full row.** Adapt [Pasky, Theorem I](https://github.com/pasky/erdos-straus/blob/89752005d0c30e3515dbe4e49887d30711f3cc20/notes/z80/EXTREME.md) by imposing the successful second row and using only a genus. Put $h=(t+1)/4$, $f(U,V)=U^2+UV+hV^2$. Apply [Fuchs–Hsu–Rickards–Schindler–Stange, §3.1 and Proposition 3.8](https://arxiv.org/pdf/2504.20289v1#page=14) to the primitive positive definite form of discriminant $D_f=-t$ and leading coefficient 1, with $A=-t$, $B=t+1$. The modulus is $R$ times the product of those primes among $3,5,7$ not dividing $t(t+1)$. Prescribe $-4\bmod R$ and $1$ at the other factors. The modulus is coprime to $2D_fB$, $B$ is even, $(A,B)=1$, and both the prescribed class and its difference with $A$ are units. In particular $R\nmid t-4$.

This supplies the stated lower count of primes with $p+t=(t+1)F$, where $F$ is primitively represented by a form in the genus of $f$. The additional squarefree and valuation conditions in §3.1 can be dropped. **There is no need to use Theorem 3.9**, whose proof of the generalization from squarefree inputs is omitted there. The genus gives a primitive representation by $f$ locally at every prime, since the equivalence matrices are invertible over each local integer ring.

For each odd $\ell\mid t$ one has $p\equiv F\bmod\ell$ and $4F=(2U+V)^2+tV^2$ locally, making $p$ a nonzero square modulo $\ell$. At primes dividing $t+1$ we have $p\equiv1$, which accounts for $3,5,7$ together with the chosen progression. At 2, either $8\mid t+1$, or $h$ is odd and the primitive local pair makes $F$ odd. Thus $p\equiv1\bmod8$. These square conditions give exactly the six indicated classes. For $t=3$ they give $p\equiv1\bmod840$.

Every prime factor $r$ of $x_t=hF$ has Jacobi symbol $(r/t)=+1$. For odd $r\mid h$ this follows from $-t\equiv1\bmod r$ and reciprocity. For odd $r\mid F$, the identity for $4F$ and primitivity force $V\not\equiv0\bmod r$ and $-t$ square modulo $r$ (also $r\nmid t$). Reciprocity again applies. An even factor requires $t\equiv7\bmod8$. Also $(p/t)=1$ by the same local square calculation. Hence all divisors of $(px_t)^2$ have positive symbol, whereas the required class $-px_t$ has negative symbol. This forbids the full row.

## The digital obstruction

Suppose a finite automaton identifies the misses on the promise. Intersect its accepting set with the displayed residue conditions and $p>R$, all regular, so its prime inputs accepted are exactly the desired misses. Canonical expansions cause no problem since leading zeros can be ignored. Reversal of regular languages handles the other digit order. Replacing input $x_t$ by $p$ also preserves regularity via the fixed relation $4x_t=p+t$, which is checked by bounded carries on equally padded words followed by projection.

By [Adamczewski–Drmota–Müllner, Theorem 1.4](https://arxiv.org/pdf/2009.14773v2#page=4) the logarithmic density along primes, zero here by partial summation of the ordinary density bound on the prime indices (weights $1/n$ on the $n$th prime), equals the logarithmic density on integers coprime to some fixed $m$. Intersect the regular language again with $(n,m)=1$. Its ordinary logarithmic density is zero, since the sequence of such integers grows linearly in its index. It still contains every accepted prime outside the divisors of $m$.

A regular language of integers of logarithmic density zero has $O(X^{1-\delta})$ members up to $X$ for some $\delta>0$. To see this, start after a uniformly random nonzero first digit and then choose each digit independently and uniformly. No reachable closed strongly connected component can contain an accepting state. Otherwise the Cesàro average of the acceptance probabilities is positive by the finite-state Markov chain theorem, and the contribution of length $j$ words to the harmonic sum is at least $(1-1/k)$ times that probability. Outside closed components, a fixed number of steps gives a uniformly positive chance of entering one. Survival therefore decays exponentially in the length, giving the power saving by summing over lengths. This contradicts the lower count.

## Scope and sources

The inspiration is [Kokuno's finite-memory packet](https://github.com/KokunoYumeto/erdos-straus-workbench/blob/67eef9516c69c5c7f6b51ac237f8d4cf47028649/work/MC-ES-PACKET-R107-002/README.md). Its diagonal construction allows composite $p$. The new argument uses a different promise and does not address its separate coefficient or vector observables. It uses the stated analytic results without a local kernel verification or independent audit of their full proofs.

December 13 Chicago, 8:59 pm. The scan found [Pasky z107](https://github.com/pasky/erdos-straus/blob/89752005d0c30e3515dbe4e49887d30711f3cc20/STATUS.md), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/tree/e709fd6011fb184e9f31291c89cbc0d14bd67f64), [OpenAI](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), [the Collatz project](https://github.com/cktang88/collatz/commit/55cc1975d265883e63e9bcc86c329f8e08cf354c), [Lean projects](https://github.com/search?q=erdos-straus+language%3ALean&type=repositories), [solver notebooks](https://github.com/Tne-max/erdos-straus-solver) and [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2). OpenAlex surfaced the [December 12 composite-multiplier record](https://doi.org/10.5281/zenodo.25137343), the same work previously used for [column elimination](AllColumns.md). Its stated exceptional-set exponent does not force a hit at a prescribed prime. Problem 242 returned 403 and issue 3952 was still closed with five comments.
