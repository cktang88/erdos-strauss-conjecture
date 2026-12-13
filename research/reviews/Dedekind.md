# Independent review of the inverse rectangle

Reviewed [the note](../Dedekind.md) and [the Lean module](../../ESC/Dedekind.lean) at SHA-256 prefixes 9107ebfbfdc5 and 9a6e2a158543. No blocking error found. The pair count and hit upper bound are paper arguments. Existence of a hit remains open.

## Dependencies and scope

I independently ran Lean 4.36 on the source with axiom reports for **Box.short**, **Box.factors**, **Box.candidate**, **Box.win**, **Box.encode** and **example_hit**. They use subsets of the three ordinary axioms propext, Classical.choice and Quot.sound. There is no GRH assumption in these local proofs. Box itself does not require $t\ge19$. The growing rectangle ensures that extra cutoff eventually.

I checked the [primitive Dirichlet statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179-L210) and the separate [field formulation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L245-L262) at the pinned revision without rebuilding the external project. Euler factors removed for induced characters only add zeros on $\Re s=0$. [Lamzouri–Li–Soundararajan](https://arxiv.org/html/1309.3595v3#S1.Thmcorol1) supply the explicit GRH bounds in Corollaries 1.1–1.2, with the stated thresholds. [Treviño, Theorem 3](https://arxiv.org/html/1412.3062v2#Thmtheorem3) applies with $k=2$. The unconditional seed suffices because $20p^{-1/2+\varepsilon}q^{3/2}\le20p^{-1/4+\varepsilon}\to0$.

Here “negative” refers to the Legendre symbol. The congruence gives $(av/p)=-1$ without selecting the negative coordinate. The strict inequality $p^2t^2<16qv^2\cdot qa^2$ even gives $t^2<qa^2$. The sign in the missing test is correct since $4qa(a+v)\equiv4qa^2+1\bmod t$ and $4qa$ is invertible there. For a hit, $4quav=p(a+v)+u$ implies both encoded factors are positive. The divisor argument counts at most $p^{1+o(1)}/(qN)$ hit pairs inside this rectangle. It gives no obstruction to another representation at the same offset.

## Uniformity checks

The zero mode has lengths $N/d+O(1)$ and $p/(20d\sqrt q)+O(1)$, multiplied by $(p-1)/p^2$. Endpoint and normalization errors cost $O(1)$ per $d$. Frequencies with one zero coordinate give $-1$, and the other nonzero frequencies obey Weil's bound. The main term is $J/(20\zeta(2))=3J/(10\pi^2)$. In the middle range $d<p$ ensures the progression step $p$ is invertible modulo $d^2$. The large range counts each triple $(d,x,y)$ separately and costs $O(JL^2p/J^2)$. All errors are uniform for fixed $\varepsilon$.

I independently enumerated $v$ first, computing $a=(4qv)^{-1}\bmod p$. For $p=534601$ I recovered 17 pairs, 14 offsets and the unique hit $(3863,30358,11407)$ with $u=3$. Direct cross multiplication checks the denominators $(150657,1183962,815025100257602)$. For $p=729242089$ I recovered 7062 pairs, 5779 offsets and zero hits.

## A paper refinement for pair supply

The same asymptotic survives at $J\ge\sqrt p(\log p)^{11}$, keeping $N\le p/(20q)$. Set $L=(\log p)^8$. The small and large errors divided by $J$ are now $O(1/\log p)$ and $O((\log p)^{-6})$. For the middle range write $n_j=m_0+pj$ with $m_0=(pt_0+1)/(4q)$, so $0<m_0<p$. Let $M_j$ count $L<d\le J/L$ with $d^2\mid n_j$. Then $\sum_{0\le j<J} M_j\ll J/L$ and $M_j\le\tau(n_j)$.

Apply [Shiu's Brun–Titchmarsh theorem](https://doi.org/10.1515/crll.1980.313.161) to the multiplicative function $f=\tau^3$, with $f(\ell^a)\le8^a$ for prime $\ell$ and $f(n)\ll_\eta n^\eta$ for every $\eta>0$. Use dyadic intervals $(X/2,X]$ down from $2p(J+1)$ while $X\ge p^{5/4}$. The reduced class is $m_0\bmod p$ and $p<(X/2)^{0.9}$ eventually. The bound per interval is
$$
\ll \frac{X}{(p-1)\log X}\exp\!\left(\sum_{\ell\le X,\ \ell\ \mathrm{prime}}\frac8\ell\right)
\ll (X/p)(\log X)^7.
$$
The remainder costs $p^{1/4+o(1)}$ by the trivial divisor bound. Thus $\sum_j\tau(n_j)^3\ll J(\log p)^7$, and Cauchy gives
$$
\sum_j M_j\tau(n_j)\le
\left(\sum_j M_j\right)^{1/2}
\left(\sum_j \tau(n_j)^3\right)^{1/2}
\ll J/\sqrt{\log p}.
$$
At the new lower endpoint this yields candidate offsets through $O(p^{2/3}(\log p)^{11})$ unconditionally or $O(\sqrt p(\log p)^{13})$ under Dirichlet GRH. The earlier power saving for the hit fraction requires the original larger lower bound on $J$. This refinement concerns supply alone.
