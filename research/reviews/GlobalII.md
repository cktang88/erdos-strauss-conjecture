# Independent review of the simultaneous Type II test

**Verdict, December 12, 2026 UTC.** The [Lean file](../../ESC/GlobalII.lean) and [note](../GlobalII.md) at SHA-256 prefixes `2e5cd59f7da2` and `9d498b5219a8` agree. I rebuilt the file with Lean 4.36 and imported the five public theorems. Their only axioms were `propext`, `Classical.choice` and `Quot.sound`. The supply of distinct negative prime factors holds independently of any failure assumption. The proof uses failure only to reject the congruence for every multiple of a selected prime dividing the form.

## Scope of the supply

A prime $q$ dividing $N_i=p+4di^2$ cannot divide $d$, since that would give $q=p$ and $p\mid d$ despite $0<d<p$. Thus a lower bound $L$ on negative primes **outside** the factors of $d$ suffices. For $0<i<j$ and $2j<L$, any shared negative prime would divide $(i+j)(j-i)$ while exceeding both positive factors. Hence the $\lfloor(L-1)/2\rfloor$ selections are distinct for a fixed $d$. They need not be distinct as $d$ varies. At $p=1201$ the pairs $(d,i)=(11,2),(44,1)$ both give $N_i=1377$ with negative prime 17.

For a successful divisor $z$, the hypothesis $4di\mid z+1$ yields $z\equiv3\pmod4$ and $J(d,z)=J(i,z)=1$. Jacobi reciprocity at $p\equiv1\pmod4$ then gives $J(z,p)=J(-4di^2,z)=-1$, also for composite $z$. The theorem `rescue_negative` needs no primality assumption on $p$. The restriction to the union of multiples of negative primes is exact. The selection in `simultaneous` alone need not include a factor of a given successful divisor.

## Algebraic overlap

I checked in a separate Lean test that $z+1=4dib$ alone implies
$$
z\mid N_i\quad\Longleftrightarrow\quad z\mid bp+i\quad\Longleftrightarrow\quad z\mid 4pdb^2+1 .
$$
Indeed with $S=bp+i$ and $T=4pdb^2+1$, we have
$$
bN_i=S+iz,\quad 4diS=N_i+pz,\quad 4dbS=T+z,\quad iT=S+bpz.
$$
Thus the complementary divisibility provides no independent restriction. The linear form already suffices by [`quick_of_linear`](../../ESC/Remaining.lean) with $u=i,a=b,s=z$. In `rescue` the exact transfer through the fixed row allows $h=dib$ to exceed the short cutoff. The corresponding parametrization occurs in [Dahan, Theorem 2.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex#L240-L271) for primes $1\bmod24$. [Hughes's Lean involution](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) concerns a fixed offset. Neither comparison supplies pointwise positivity for this family.

## Independent tests

I reran the note's code and checked the relevant factors by trial division and Euler's criterion.

* At $p=1201,d=11,L=13$, the six forms are $1245,1377,1597,1905,2301,2785$. Their negative primes are respectively $83,17,1597,127,13,557$. None has a divisor in the target class. Nevertheless $j=6,r=108$ works in the fixed row since $108\mid306^2$ and $23\mid306+108$.
* At $p=2521,d=11,i=2$, the sole hit is $z=87$ in $2697=3\cdot29\cdot31$. It gives $h=22$ while $3h^2>630$.
* At $p=204481,d=11,i=3$, the three factors $19,41,263$ are all negative. Only $263$ among the eight divisors is $-1\bmod132$. The two other selections miss every multiple.

I checked `QuickII` at all three inputs in Lean, using the explicit fixed row at the first and `rescue` at the latter two. A proof of existence still needs to force a suitable residue among divisors.
