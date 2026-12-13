# Independent review of parity at arbitrary multipliers

**Pass.** I replayed [AllParity.lean](../../ESC/AllParity.lean), SHA-256 prefix 29af6190bebc. Lean 4.36 reported only propext, Classical.choice and Quot.sound for localize, mem, paired, exact, iff_match and conjecture_iff.

## Scope and arithmetic

Write $m=\ell n$, $N=p^2+mv$, with $p,\ell>0$, $n$ odd and $\gcd(p,m)=1$. The equivalence in **exact** works even for $v=0$, $n=1$, composite $p$ or repeated prime factors of $n$. No coprimality of $\ell,n$ is required. For divisors satisfying $\ell\mid s+p$, the label $x=(s+p)/\ell\bmod n$ counts distinct classes of $s\bmod m$ since two labels coincide exactly when $m\mid s-s'$. The filter keeps $\gcd(s-p,n)=1$. This difference is an integer and may be negative.

* The complement $w=N/s$ also satisfies $\ell\mid w+p$ by cancellation of $p$. For its label $y$, expansion gives $\ell xy=p(x+y)\bmod n$. In the ring, $(\ell x-p)(\ell y-p)=p^2$ makes both denominators units, so the partner is unique even with zero divisors.
* The identity $(\ell x-p)(\ell y-2p)=-p(\ell x-2p)$ shows that the filter is invariant. A fixed point satisfies $x(\ell x-2p)=0$. On the retained set cancellation gives $x=0$. Conversely a represented zero always survives, using odd $n$, and its partner is zero. When $n=1$ the ring is trivial and the support is empty or a singleton, as required.
* In **iff_match** the decomposition $du=2^k n$ uses the entire odd part, with $\ell=4\cdot2^k$ and $v=u$. This gives $N=p^2+4du^2$ and $m=4du$. The hypotheses $p$ prime and $0<m<p$ give coprimality. The sign and lower bound on $d$ remain part of **Wins**. They are absent from **exact**.

Thus the parity formulation covers the complete [norm search](../../ESC/NormDivisor.lean), including composite multipliers. The obligation still asks for an admissible choice yielding odd cardinality for each Core input after First fails. A bound on the number of represented classes alone does not control that parity. A filter depending on the input can even discard every class.

## Independent finite controls

I enumerated divisors by trial division through the square root, reducing $s$ directly modulo $m$. Across $1\le p\le27$, $1\le\ell\le12$, odd $1\le n\le21$, $0\le v\le7$ and $\gcd(p,m)=1$, all 15,040 tests agreed. There were 2,536 cases with $\gcd(\ell,n)>1$, 1,640 cases with $n=1$ and 2,067 hits. Omitting the unit filter gave 1,884 incorrect predictions.

The following controls have prime Mordell input, negative Jacobi symbol at $d$, and $4du<p$. No Core claim is made.

| $(p,d,u)$ | $(\ell,n)$ | Classes before filter | Retained | Actual targets |
|---|---|---:|---:|---|
| $(17929,55,1)$ | $(4,55)$ | 5 | 4 | none |
| $(3049,33,3)$ | $(4,99)$ | 12 | 7 | $119,78131$ |
| $(1801,77,2)$ | $(8,77)$ | 3 | 3 | $47,69039$ |

In the first row the unwanted fixed class $199\bmod220$ has $\gcd(199-p,55)=5$. In the second row the discarded classes have gcd values 3, 9 and 99, with counts 2, 2 and 1 respectively. Hence unfiltered parity can fail in either direction. In the last row keeping $(\ell,n)=(4,154)$ instead would discard all seven unfiltered classes, including the target. For failure of coprimality take $(p,\ell,n,v)=(9,2,3,1)$. The norm 87 has target 3 modulo 6, yet the retained residues are 1 and 5.

## Paper refinement by gcd

The same argument recovers **all sign choices on the odd prime powers**. Partition the distinct classes by $D=\gcd(s-p,n)=\gcd(\ell x-2p,n)$. The preceding partner identity preserves $D$ exactly. At a fixed point, $x$ and $\ell x-2p$ cannot share any prime of $n$ because $2p$ is a unit. Hence $D$ must be unitary, meaning $\gcd(D,n/D)=1$, and $\gcd(D,\ell)=1$. The other parts have even cardinality.

For such a unitary $D$ coprime to $\ell$, a fixed label in that part is uniquely determined by
$$
x\equiv0\bmod n/D,\qquad \ell x\equiv2p\bmod D.
$$
These congruences also suffice for a represented label to be fixed, by the bilinear equation and uniqueness of the partner. Thus the part has odd cardinality precisely when a divisor $s\mid N$ satisfies
$$
\ell(n/D)\mid s+p,\qquad D\mid s-p.
$$
Only $D=1$ gives the prescribed target. In particular, when every prime of $n$ already divides $\ell$, all classes automatically pass the unit filter. This observation gives no general guarantee that any desired part has odd size.
