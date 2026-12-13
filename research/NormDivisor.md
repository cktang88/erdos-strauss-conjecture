# A norm divisor with no ordering constraint

[Lean criterion](../ESC/NormDivisor.lean) · [Review](reviews/NormDivisor.md) · [Safe prime tests](SafePrime.md) · [Inverse rectangle](Dedekind.md)

After the [Core](../ESC/Leaves.lean) exclusions, suppose the shorter fixed branch also fails. The conjecture is equivalent to finding, at every such $p$, positive $d,u$ with $d\ge11$, Jacobi symbol $(d/p)=-1$ and $4du<p$ such that

$$
N=p^2+4du^2\quad\text{has a divisor}\quad s\equiv-p\pmod{4du}.
$$

This route includes offset 11. Unlike the third [adjustable window](Windows.md), the test needs no upper bound on $s$. The norm identity itself occurs in that earlier window. The new step uses both halves of its divisor set with the same target.

## Why the test is exact

Write $m=4du$ and $sw=N$. Then $s\equiv-p\bmod m$ implies $p(w+p)\equiv0\bmod m$. Coprimality lets us cancel $p$. Put $a=(s+p)/m$ and $v=(w+p)/m$. Expanding gives $mav=p(a+v)+u$. Thus $u\mid a+v$ and for $t=(a+v)/u$ we have $pt+1=4dav$. This is a reciprocal pair. [Normalization](Unitary.md) preserves $t$ under the two exclusions, though the multiplier can change. Conversely, for a primitive hit $a<v$ take $u=(a+v)/t$ and $s=(4da^2+1)/t$. Then $s+p=4dua$, $s<p$, and $a\ge2$ forces $4du<p$. Squaring recovers the target divisibility. These implications are Lean theorems.

## A way to force the residue

[NormGrowth](../ESC/NormGrowth.lean) joins [prime-order product growth](../ESC/Toggle.lean) to the norm equation. Choose a prime-order group $G$ with a multiplicative map $\phi$ to residues modulo $m$. Allocate factors $B_i$ and a fixed multiplier $r$ such that $r\prod B_i\mid N$. For each $i$, supply a base residue $c_i$ and nonempty $A_i\subseteq G$. Each $x\in A_i$ must be realized by a divisor of $B_i$ congruent to $c_i\phi(x)$. If
$$
\sum_i (|A_i|-1)\ge |G|-1,\qquad r\prod_i c_i\cdot\phi(z)=-p\bmod m
$$
for some $z\in G$, the theorem gives an actual opposite pair. Repeated factors consume multiplicity in the product condition. This is useful when the individual choices are easy to certify, e.g. two divisors with equal residues modulo 4 and distinct residues in the square subgroup modulo a safe prime. The [review](reviews/NormGrowth.md) gives a working example at 24481 and shows why using one factor too many at 141121 would yield a false positive. Producing such a list for every remaining input is open.

## Moving binary forms applied to the norms

**Limit of this approach.** The [translation experiment and conditional construction](NormSwitch.md) show how maximal radical size can coexist with simultaneous misses for fixed lists under Schinzel H and the early exclusions. The construction allows Type II solutions.

This **conditional paper deduction** uses the [moving binary forms statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L174-L197) directly. The [Collatz comparison](https://github.com/cktang88/collatz/blob/3ae0b76a1dc3567c7f6ac4062c0cbe23de1fabb6/alpoge/OPENAI_DECEMBER.md) suggested counting exceptions by choosing only a fixed number of offending factors. This statement has not been checked locally.

Fix $0<\delta<1$. Let $H=H(p)\ge1$ with $\log H=o(\log p)$. Among **all distinct** $n=du^2\le H$, at most $\lfloor 1/\delta\rfloor$ can have
$$
\operatorname{rad}(p^2+4n)\le p^{2-\delta}
$$
once $p$ is sufficiently large. In fact let $k=\lfloor1/\delta\rfloor+1$. From any $k$ offending values form
$$
F(X,Y)=Y\prod_{i=1}^k (X^2+4n_iY^2).
$$
The degree $2k+1$ is fixed. The roots are disjoint and simple since the $n_i$ are distinct and positive. The form is primitive with unit coefficient of $X^{2k}Y$, and height at most $k\log(1+4H)$. At $P=[p:1]$ over the rationals the truncated count is the log radical of the product, at most $k(2-\delta)\log p$. The factor $Y$ increases the degree for free. The claimed lower bound is $(2k-1-\eta)\log p-o(\log p)$ for any fixed $0<\eta<k\delta-1$, a contradiction.

For each nonexceptional norm, the product of primes occurring exactly once exceeds $p^{2-2\delta}/(1+4H/p^2)$ by squaring its radical and dividing by the norm. One large prime may account for it. The [exceptions for 11](SafePrime.md) allow arbitrarily many prime factors equal to 1 modulo 44. A height bound alone neither excludes these patterns nor controls how many prime factors have usable residues. Different representations of the same $n$ count only once.
