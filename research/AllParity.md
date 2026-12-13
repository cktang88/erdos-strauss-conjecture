# An exact parity test at every multiplier

[Lean proof](../ESC/AllParity.lean) · [Arithmetic checks and sign refinement](reviews/AllParity.md) · [Prime case](NormParity.md)

Write $m=\ell n$ with $n$ odd, $p,\ell>0$, $\gcd(p,m)=1$ and $v\ge0$. For every positive divisor $s$ of $N=p^2+mv$ with $\ell\mid s+p$, form the class
$$
x=\frac{s+p}{\ell}\pmod n.
$$
Keep the class if $\gcd(s-p,n)=1$. Count each class once, including when several divisors give the same class.

**The number of retained classes is odd if and only if some divisor of $N$ is $-p\bmod m$.** The theorem allows repeated primes, composite $p$ and factors shared by $\ell,n$. No quadratic character assumption enters this calculation.

## Why the test works

The complementary divisor $w=N/s$ also satisfies $\ell\mid w+p$ by cancellation modulo $\ell$. Write $s+p=\ell a$, $w+p=\ell b$. Then $\ell ab=p(a+b)+nv$. In the ring modulo $n$ the corresponding classes satisfy $\ell xy=p(x+y)$. Therefore
$$
(\ell x-p)(\ell y-p)=p^2,\qquad
(\ell x-p)(\ell y-2p)=-p(\ell x-2p).
$$
The first identity makes $\ell x-p$ invertible. Hence $y$ is uniquely determined by $x$ even if different divisors supplied $x$. The second identity preserves the filter. At a fixed point $x(\ell x-2p)=0$, so the filter forces $x=0$. Zero survives whenever present because $2p$ is a unit. All other retained classes pair off. This is the reason to count distinct classes.

At $p=17929$, $m=4\cdot55$ and $v=1$ the unfiltered support has five classes, including the unwanted fixed class from $s\equiv199\bmod220$. Four survive and no divisor hits. At $p=3049$, $m=4\cdot99$ and $v=3$ the count changes from twelve to seven and the divisor 119 works. Both are prime controls. The [independent enumeration](reviews/AllParity.md) gives more examples and the decomposition of discarded classes by gcd.

## Applying this to Erdős–Straus

[AllParity.iff_match](../ESC/AllParity.lean) takes $du=2^k n$, $\ell=4\cdot2^k$ and $v=u$. Under the sign and size assumptions of [NormDivisor.Match](NormDivisor.md) this gives the same norm $p^2+4du^2$ with only the power of two in the first divisibility test. [AllParity.conjecture_iff](../ESC/AllParity.lean) asks for odd retained support for some $d\ge11$, $(d/p)=-1$, $u>0$, $4du<p$ whenever [Core](../ESC/Leaves.lean) holds and the first root test fails.

This reformulation is useful only if parity can be controlled without finding the target first. For example, an operation at a common divisor of two norms would have to preserve or explicitly change the filter and account for coincident classes after multiplication. Counting the factors of the two norms separately would lose both effects.
