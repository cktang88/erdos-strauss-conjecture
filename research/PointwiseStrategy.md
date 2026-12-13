# A sign criterion from binary carries

[Lean](../ESC/PointwiseStrategy.lean) · [Projected pairs](ProjectiveTensor.md) · [Earlier analytic obstruction](PointwiseMoment.md)

**New test.** Under failure, projected comparisons with odd displacement and a common multiplier on alternate steps force every earlier even label to carry the starting sign. It yields a sharp criterion for rows with a sequence of successive squares up to sign. The criterion also shows why obtaining a full cycle of projected classes can leave a projected row without an opposite pair.

## Exact cancellation in Lean

Take a prime $p\equiv1\bmod4$, $\chi$ its quadratic character. Write $a\sim b$ when some direct or reciprocal row contains both as divisors and $a\equiv\pm b$ modulo its offset. The earlier [positive product lemma](../ESC/ProjectiveTensor.lean) gives $\chi(ab)=1$ under failure. Thus
$$
qa\sim b,\qquad c\sim qb\qquad\Longrightarrow\qquad \chi(a)=\chi(c)
$$
under failure. This is `cancel`. The rows can be different.

Let $h$ be odd and $X_0,\ldots,X_{2n+h}$ satisfy $X_{i+1}=qX_i$ for even $i<2n+h$ and $X_i\sim X_{i+h}$ for $1\le i\le2n$. Adjacent comparisons at $i=2j+1,2j+2$ have exactly this form. The second upper index is odd, so the multiplier lands on the opposite side. Hence $\chi(X_0)\ne\chi(X_{2n})$ suffices for a solution by `force_even`. Both theorems checked with only `propext`, `Classical.choice` and `Quot.sound`.

## Sharp row criterion on paper

Let $t\equiv3\bmod4$ be the offset, and $g$ a unit of odd order $h$ modulo $t$. Take $L\ge1$ positive integers $q_j$ with $\prod_{j=0}^{L-1}q_j\mid K$ for the row integer $K$, such that
$$
q_j\equiv(-1)^{e_j}g^{2^j}\pmod t,\qquad e_j\in\{0,1\}.
$$
Use the divisors $X_i=\prod_{j:i_j=1}q_j$ for the binary digits $i_j$ of $0\le i<B=2^L$. Their residues are $(-1)^{f(i)}g^i$ for $f(i)=\sum e_j i_j\bmod2$. Since $g$ has odd order, equality up to sign is precisely equality of indices modulo $h$. Also $e_j$ records the negative character at $p$ by [row transfer](../ESC/SharedLabel.lean), since Jacobi at $t$ is positive on every element of odd order.

If $B\le h$ there is no opposite pair among these labels. If $B>h$, **there is no opposite pair if and only if**
$$
f(h)=0,\qquad e_j=0\quad(1\le j<L,\ 2^j<B-h).
$$
Indeed a miss is precisely $f(i)=f(i+h)$ for $0\le i<B-h$. The first value gives $f(h)=0$. Adjacent differences are
$$
f(i)+f(i-1)=\sum_{j=0}^{v_2(i)}e_j\pmod2.
$$
For $i=2^j<B-h$, $j\ge1$, the shifted difference is $e_0$ because $h$ is odd. Subtracting the successive prefix equations forces exactly the displayed zeros. Conversely, for every $0<i<B-h$ both $i$ and $B-(i+h)$ lie between 1 and $B-h-1$. Since $v_2(i+h)=v_2(B-i-h)$, the displayed zeros give equal adjacent differences. Induction gives the full interval of equalities.

In particular any negative $q_j$ with $j>0$ and $2^j<B-h$ suffices. This direction is also an application of `force_even` at $2n=2^j$. When $B>2h$ every generator must have positive sign on failure. The precise borderline matters.

## Actual complete projected support without a hit

Take $t=79$, $h=39$, $g=9$ and
$$
(q_0,\ldots,q_5)=(149,2,83,569,19,113).
$$
The residues are $70,2,4,16,19,34$ and the negative bits are exactly 0 and 5. Put $K=156421\prod q_j$. The extra prime is 1 modulo 79. Then $p=4K-79=18905741550935929$ is prime in class 529 modulo 840. Here $B-h=25$ and $39=32+4+2+1$. All the required zeros and $f(h)=0$ hold. The row has all 39 projective classes but no opposite pair, including divisors using the extra prime. This is a control on the projected comparisons among divisors of $K$. The [full offset test](Saturation.md) uses divisors of $pK$. It succeeds here, since $113+83p=79\cdot19862994287692180$.

~~~python
from sympy import isprime, divisors, n_order
from math import prod
qs = [149, 2, 83, 569, 19, 113, 156421]
K = prod(qs)
p = 4*K-79
assert all(map(isprime, qs+[p])) and p%840==529 and n_order(9,79)==39
S = {d%79 for d in divisors(K)}
assert len(S)==39 and not any((-d)%79 in S for d in S)
~~~

## Strategy and live sources

The [December 7 character-support paper](https://arxiv.org/abs/2612.10414v1) studies cyclotomic divisibility of Fekete polynomials. The idea worth testing here is a vanishing criterion for the entire sign sequence. Above the digit product $\prod_j(1+(-1)^{e_j}z^{2^j})$ has coefficient $(-1)^{f(i)}$. Its agreement after shifting by $h$ can be decided exactly without a size estimate. The paper's theorem itself concerns a different polynomial.

[Trybushnyi v2](https://arxiv.org/abs/2611.14167v2) bounds an exceptional set. The new [divisor-problem exponent](https://arxiv.org/abs/2612.02554v1) concerns a cumulative error. The [least nonresidue estimate](https://arxiv.org/abs/2607.14515v1) adds pair-correlation hypotheses to GRH. None of these estimates gives a shared sequence of comparisons at one prescribed prime. The targeted refresh included [OpenAI math](https://github.com/openai/math/pull/8), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean/commit/91ef9392639e68c097af2cf242dca29322aa7443), [Pasky](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a), [Type II](https://github.com/mathdiscoveries/erdos-straus-type-ii/tree/1696f8277cde3ab04e413e061ccad378e2d65984), and [notebooks](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). OpenAlex was rate limited.

**Priority.** The single-row factor pattern is restrictive. The checked cancellation permits replacing each comparison independently by a different row. Test whether the [equal direct and unrestricted reciprocal comparisons](NeutralSpan.md) admit transport from 1 to a prescribed nonresidue by a sequence of these cancellations. The universal supply is open.
