# Independent review of scaling and repeated events

**December 12, 2026 UTC.** I found no gap in [Amplify.lean](../../ESC/Amplify.lean) or [the strategy note](../Strategy.md). The reviewed SHA-256 prefixes were `c6b754461c9b` and `b899304102e0`. I recompiled the module with Lean 4.36.0, appending `#print axioms` for all eight public theorems. Every dependency list was contained in `propext`, `Classical.choice`, `Quot.sound`. The asymptotic estimates and the proposed next test are outside the formalization.

## Scope of the comparison

I checked the latest arXiv record for [Trybushnyi, v2, December 8](https://arxiv.org/abs/2611.14167v2), its [formalization record](https://doi.org/10.5281/zenodo.24976623), and the latest version of [Liu, §3.1](https://doi.org/10.5281/zenodo.24885114). In Trybushnyi's Lemma 2.1 with $K=4$, set $i=acd$, $r=a^2d$, $q=4i-1$. Then $r\mid i^2$ and $c(n+4r)\equiv nc+a\pmod q$. As $c\mid i$, cancellation modulo $q$ is valid. Liu's index estimate for a fixed polynomial applies to $F(m)=pm$ with constants allowed to depend on $p$. Its Type II conclusion at rough composite inputs explicitly requires the remaining denominator to be coprime to the input, which precludes division by $m>1$. The unrestricted existence conclusion does not specify the needed divisibilities.

## Transfer and counting

For $n=mp$ the congruence gives $qx=mpi+r$. Since $q$ is coprime to $i^2$ and hence to $r$, multiplying by $i$ gives $r\mid xi$. Thus $k=xi/r$ is a positive integer, and substitution verifies the equation with denominators $x,mpi,mpk$. If $m\mid x$ then $m\mid r$. The converse cancels $q$ only **after** $m\mid r$ is known. Substituting $r=mc$ into the event gives $mc\mid i^2$ and $q\mid m(p+4c)$, precisely the lift criterion. At a prime $p=4M+1$ with $3\mid M$, the existing transfer and short-row equivalences handle any positive index of such a base event.

Prime valuations give an independent check on the multiplier count. For $m=\prod\ell^{e_\ell}$, the least $i$ with $m\mid i^2$ is $\prod\ell^{\lceil e_\ell/2\rceil}$. Writing $m=ab^2$ with $a$ squarefree gives this least index as $ab$. Counting all $a,b$ with $ab\le H$ therefore upper-bounds the number of possible multipliers. At $H=8,35,100$, direct divisor enumeration gives 17, 105, 359 distinct possibilities, versus the upper bounds 20, 131, 482.

For $1\le p,i\le35$, $1\le m\le30$ and $r\mid i^2$, I tested 295,050 tuples by direct integer arithmetic. There were 4,319 events, of which 336 transferred. Every event passed both integrality checks and the cleared equation, and $m\mid x$ agreed with $m\mid r$. For prime $p>i$ I checked $1\le e\le19$ on each event, finding no integral $xpi/(x+epi)$ in 17,176 attempts. The general proof uses $p\nmid x$ to force $y=pj$ and $p\mid i-j$ with $0<i-j<p$. This excludes the single-term merge. A transformation changing both multiples is still open.

## Moments

For fixed $i,c$, the number of lifts is $\tau(i^2/c)$. Repeating the same indicator with this multiplicity gives a diagonal second-moment contribution with the **square** of the multiplicity. This argument permits different labels to describe identical congruences since all omitted products are nonnegative. For a reproducible check at $H=4$, enumerate each integer input from 1 to $\operatorname{lcm}(3,7,11,15)=1155$ and sum the multiplicities for the satisfied labels. I obtained

$$
(A_0,A_1,A_2)=(316/231,632/231,80/11),\qquad
\mathbb E Z^2=15956/1155.
$$

The mean is $632/231$ and 899 inputs have at least one hit. The full second moment exceeds $A_2$.

At a prime power $\ell^v$ the multiplicative coefficient of the $j$th sum is $\sum_{b=0}^{2v}(b+1)^j$, so the prime coefficients are $3,6,14$. Cancelling the matching zeta powers leaves absolutely summable local tails at 1 and positive real local factors. The harmonic convolution gives the asserted orders, hence $A_1^2/A_2\ll(\log H)^{-2}$. This bounds the quality of the indicated moment lower bound under uniform integer sampling. It neither bounds hit probability from above nor transfers an average estimate to a single prime. The weighted diagonal inequality follows from Cauchy–Schwarz with measure $1/q_i$ per label.
