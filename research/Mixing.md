# A common target after reserving a factor

[Lean proof](../ESC/Mixing.lean) · [Reciprocal supply](SecondPrime.md) · [Density comparison](Saturation.md)

Let $p$ be prime and $pt+1=4qm$ with all variables positive. No primality of $t$ or $q$ is needed. A reciprocal witness reserving the factor $q$ has the following equivalent tests.

1. $uv\mid m$ and $t\mid u+qv$ for some $u,v>0$.
2. $D\mid m^2$ and $t\mid4D+1$ for some $D$.
3. The sum below is nonzero, over all Dirichlet characters modulo $t$.
   $$F_t(m)=\sum_\chi \chi(-4)\left(\sum_{d\mid m}\chi(d)\right)^2.$$

Thus the target for the products is independent of the reserved factor. If $m=uvw$, use $D=u^2w$. Conversely split $D=de$ with $d,e\mid m$ and write $m=ev$. Then $4e(d+qv)=4D+1+pt$. Cancel $4e$ and divide $d,v$ by their gcd to obtain the first test. Character orthogonality gives $F_t(m)=\varphi(t)$ times the number of ordered pairs $d,e\mid m$ with $t\mid4de+1$. These are ordinary complex squares. The first test supplies the second [window](../ESC/Windows.lean).

## A quantitative requirement on failure

For $L_\chi=\sum_{d\mid m}\chi(d)$, let $b_\chi=\Re(\chi(-4)L_\chi^2)$. Theorem `of_defect` proves
$$\sum_\chi\max(0,-b_\chi)<\tau(m)^2\quad\Longrightarrow\quad \mathrm{Sol}(p).$$
The principal term alone covers this negative mass. On paper, pairing divisors with their complements gives $L_\chi=\chi(m)\overline{L_\chi}$, hence $b_\chi=\Re(\chi(-q))|L_\chi|^2$. If $-q$ is a square modulo $t$, all real characters contribute nonnegatively. For arbitrary $t$ this square condition is stronger than having Jacobi symbol $+1$.

This test can work with sparse support. For $p=14449,t=75,q=11$, $m=11\cdot2239$, the full $qm$ has six divisor residues among 40 units. Modulo 75, $2239=-11$ and $-4=11^{-3}$. The order of 11 is 10 and $11^5=26\ne-1$. Thus $z=\chi(11)$ runs through the tenth roots of unity and $\eta=\chi(-1)$ runs independently through both signs, each joint value twice by character orthogonality. With $c=\Re z$, the phase is
$$\Re(z^{-3}(1+z)^2(1+\eta z)^2)=
\begin{cases}4c(1+c)^2&\eta=1,\\-4c(1-c^2)&\eta=-1.\end{cases}$$
Summing the negative parts gives $32\sum_{j=1,2}(c_j-c_j^2)=16\sqrt5-24<16$ for $c_j=\cos(j\pi/5)$. Indeed $2239+11=30\cdot75$. This calculation is on paper. Lean checks a different sparse example at $p=534601$, $t=175$, $q=13$, $D=11\cdot33946$.

On the [reciprocal progression](SecondPrime.md), $m_j=m_0+pj$ and $t_j=t_0+4qj$. Every failed row must meet the full negative mass threshold, even for **each divisor** $m'$ of $m_j$ by absorbing $m_j/m'$ into $q$. The next test is to bound these simultaneous inequalities over a block. The characters have varying moduli, and fresh prime factors alone give no such bound.

## Sources checked December 12, 2026 Chicago

[Dahan's signed spectral tests](https://arxiv.org/abs/2611.08717) use divisor ratios, including parity on prime shifts. [OpenAI's unit mixing](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/CompositeUnitMixing.lean) bounds average squared energy. [Its subset residue estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EgyptianFractions/DeterministicSubsetResidues.lean) and [short-fraction construction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ShortEgyptian/ResidueSystem.lean) permit exceptional sets. Here we use mathlib orthogonality directly with a single cofactor and composite shifts. The updated [Pasky survey](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/STATUS.md), [arXiv results](https://arxiv.org/abs/2611.14167v2), GitHub Lean search and [notebook search](https://github.com/Tne-max/erdos-straus-solver) gave no verified uniform lower bound for this count.
