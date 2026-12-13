# How many primitive slopes can one prime cover?

[Lean proof](../ESC/GlobalCover.lean) · [Reproduction](../scripts/global_cover.py) · [Linear branch](Linear.md) · [Earlier one-parameter bound](GlobalII.md)

For $p=4M+1$ prime with $3\mid M$, take any finite set $S$ of pairs $(a,u)$ of positive coprime integers with Jacobi symbol $(u/p)=-1$. Assume

$$
a\le A,\qquad L\le \lfloor A^2u/a\rfloor\le L+W.
$$

Call a prime $q$ available when **no** positive $a',u',c$ satisfy
$$q c\mid a'p+u',\qquad 4u'a'\mid q c+1.$$
This tests all directions and all divisors containing $q$, including those outside the window.

Under complete Type II failure, let $Q$ contain every available negative prime dividing at least one $ap+u$ in this window. Then
$$
|S|\le\sum_{q\in Q}\left(1+\left\lfloor\frac Wq\right\rfloor\right).
$$
The Lean statement `obstruction` works without any asymptotics. The stronger combinatorial version `count` only needs one covering divisor per pair, so any selection of negative primes suffices under failure. In particular, if $N$ such directions all require primes above $W$, at least $N$ **distinct** primes are needed, even with both coordinates varying.

## Proof and a refinement

A prime of negative sign must divide $ap+u$ by multiplicativity. Under the failure hypothesis every such prime is available by [Linear.quick_of_divisor](../ESC/Linear.lean). If $q$ is shared by distinct pairs $(a,u),(b,v)$ with $v/b>u/a$, then $q\mid av-bu$, so $v/b-u/a\ge q/(ab)\ge q/A^2$. Equal slopes coincide by primitivity. The integer levels therefore differ by at least $q$, proving the bound by partitioning each prime's levels into consecutive blocks of length $q$.

On paper one may sharpen the separation to $q/\operatorname{lcm}(a,b)$ for prime $q$. Indeed $\gcd(a,b)$ divides the determinant and $q\nmid ab$ by primitivity. For $A\ge2$ the lcm is at most $A(A-1)$ even when $a=b$. If $m>0$ slopes use the same prime, summing consecutive gaps therefore gives
$$
(m-1)Aq<(W+1)(A-1).
$$
Keeping the individual lcm values can sharpen this further.

## Sharpness and limit

The theorem `available_of_rows` gives a finite certificate of availability. A forbidden $q c=4u'a'k-1$ yields a dual hit at $h=u'a'k$ with excess $r=(u')^2k$. By [transfer](../ESC/Transfer.lean) there is $1\le j\le M$ with $r\mid(M+j)^2$ and $M+j+r=(4j-1)h$. Thus it suffices to check that none of the resulting $4h-1$ is divisible by $q$. Truncating the multiplier $h$ itself at the short bound could lose the particular prime.

Run `python3 scripts/global_cover.py` with SymPy. At $p=104161$ the 38 fixed certificates give labels as large as 34802799. None is divisible by $q=19$, a negative prime. All pairs below have $22au<p$, negative numerator $u$ and no local divisor giving Type II. In each window $q$ alone covers all pairs.

| $A$ | Pairs | Integer levels | Capacity used |
|---|---|---|---:|
| 1 | $(1,2581+19i)$ for $0\le i\le6$ | $2581,2600,2619,2638,2657,2676,2695$ | 7 of 7 |
| 7 | $(7,264),(6,229),(5,194)$ | $1848,1870,1901$ | 3 of 3 |

Even the refined inequality permits at most three pairs in the second window. These are sharp examples for the one-prime charge, verified by Python. The input survives the initial filters but has other Type II hits. Hence the examples make no claim of equality under complete failure. The geometric bound alone cannot yield a contradiction by presuming a uniform loss per available prime. A remaining step would need an independent restriction on which primes or cofactors can occur across the whole collection. Actually exhibiting an unavailable prime would already give a solution.

## Source refresh

The [Dahan divisor formulation](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) and [Hughes fixed-shift formalization](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) motivate the comparison. The refresh included [Trybushnyi v2](https://arxiv.org/abs/2611.14167v2), [issue 3952](https://github.com/google-deepmind/formal-conjectures/issues/3952), the [OpenAI release](https://github.com/openai/math/pull/8), [Adeel](https://github.com/Adeel-19U/erdos-straus-lean) and the [finite notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). No external result is assumed. All five public theorem checks reported only `propext`, `Classical.choice` and `Quot.sound`.
