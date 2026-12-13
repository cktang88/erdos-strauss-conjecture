# Referee report on the marked tensor power

**Pass.** I replayed [MarkedSpectrum.lean](../../ESC/MarkedSpectrum.lean) at SHA-256 prefix `f916a60c1233` against [the note](../MarkedSpectrum.md) at `d92bf458f862`. All six public arithmetic results use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The spectral calculation, convexity argument and additional extraction below are on paper.

## What the power sees

The [OpenAI spectral-point definition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L11-L24) requires separate blocks at every site for additivity. Here the two rows, two columns and two quotient labels are all distinct. Consequently each selected word has its own basis index on each of the three sites. Projecting the third site onto the balanced words gives an actual diagonal sum, so normalization and additivity suffice. The $2n$-th root tends to 2 even though the raw fraction retained tends to zero. This holds on the stated subtable. The full tensor of all pairs at this determinant could have a different rate. The rational-polytope argument characterizes product **divisibility**. Exact product equality also requires matching the valuations outside the listed primes and the prescribed multiplicities.

The [arithmetic tensor comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L253-L284) is not needed. Its approximation requires $Y=Z+G+L$ with $G$ entrywise divisible by $2^q$, $q\ge1$, dyadic denominator control and a small relative Frobenius error. For the original diagonal power $Y$ and balanced projection $Z$, every discarded diagonal coefficient of $L$ has absolute value at least 1 for any such $G$. Thus
$$
\frac{\|L\|_F^2}{\|Y\|_F^2}\ge 1-\binom{2n}{n}4^{-n}\longrightarrow1 .
$$
In particular this projection does not satisfy the vanishing-error hypothesis of the per-copy corollary. The [Comparator scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L22-L24) expressly excludes the general tensor bounds.

## Arithmetic controls

I independently got signed gaps $10,-7129,10737,10$ and quotient sums $64,69,95,100$ in the displayed row and column order. Both determinant-10 pairs have gcd one. For any match, even with shared factors, $a\le b$ gives $39da\le2p$ since $d\ge1$. Testing every $a,d>0$ with $ad\le180$ and $40da>3529$ gave no divisor $40da-3529$ of $3529a+10$. The Lean sieve also includes the nonpositive differences as truncated zeros, which cannot divide the positive numerator. This rules out nonprimitive matches as well. The Type II check is $19\mid3529+4\cdot25=3629$, with $25=5^2$. No assertion under complete QuickII failure follows.

## Stronger extraction after an odd-part filter

Allow different determinants $c_i>0$ and nonprimitive indices at a fixed positive $p$. For a single edge abbreviate its quotient sum by $z$ and put
$$
g=\gcd(a,b),\qquad A=a/g,\quad B=b/g,\quad C=c/g .
$$
Here $g\mid c$ by the gap formula, and the [balance identity](../../ESC/AdelicPair.lean) gives
$$
AB\cdot gz=p(A+B)+C.
$$
Require just that the odd part of $c$ divide $a+b$. Then the odd part of $C$ divides $A+B$, hence is coprime to $AB$ and divides $gz$. No coprimality with $p$ is required.

If every edge of a nonempty word passes that filter, it suffices for **solvability** that
$$
\sum_i (v_2(z_i)+2v_2(g_i))\ \ge\ \sum_i (2+v_2(c_i)).
$$
Indeed one edge satisfies $4C\mid gz$ by the odd-part observation and the single-coordinate dyadic bound. Take $d=gz/(4C)$. Then $4CdAB=p(A+B)+C$, giving denominators $CdA,CdB,pdAB$ directly. The original product divisibility hypothesis implies this weaker inequality. At primitive edges this gives an original marked pair. At a nonprimitive edge the replacement may change the indices. For $p=1009$, $a=3,b=132$, we have $c=9$, $g=3$, $z=344$ and $4c\nmid z$. Nevertheless $C=3$, $A=1,B=44$ and $d=86$ give a solution by this rule.

The control at 3529 evades the filter on its first pair since $5\nmid59+843$. The remaining existence question is to obtain a word on the filtered support with the stated dyadic sum. A large unfiltered spectral value alone gives no such word.
