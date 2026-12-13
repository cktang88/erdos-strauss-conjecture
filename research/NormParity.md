# Parity detects a target norm divisor

[Lean proof](../ESC/NormParity.lean) · [Norm criterion](../ESC/NormDivisor.lean) · [Original safe-prime test](reviews/SafePrime.md)

Let $p\equiv1\bmod4$, let $q\equiv3\bmod4$ be prime with Jacobi symbol $(q/p)=-1$, and let $u>0$ satisfy $\gcd(p,4qu)=1$. Set
$$
N=p^2+4qu^2,\qquad m=4qu,\qquad
S=\{s\bmod m:s\mid N,\ 4u\mid s+p\}.
$$
**The target $-p\bmod m$ occurs if and only if $|S|$ is odd.** Count distinct residues. No primality of $p$ or $(q-1)/2$ is needed. The conclusion holds even when $q\mid u$.

Theorems **NormParity.card_eq** and **NormParity.exact** give this equivalence. At $u=1$ the filter is $s\equiv3\bmod4$, handled by **NormParity.one**. For prime $p$, $11\le q$ and $m<p$, **NormParity.of_odd** gives **NormDivisor.Match**, hence a reciprocal pair by [NormDivisor.opposite](../ESC/NormDivisor.lean). All ten public theorems in the new module checked with only propext, Classical.choice and Quot.sound. No external mathematical hypothesis is used.

## Why there is only one possible fixed residue

For a filtered divisor $s$ write $s+p=4uA$. Reduction of $A$ modulo $q$ labels its class in $S$ bijectively since $4qu\mid s-s'$ is equivalent to $q\mid A-A'$. If $q\mid u$, reducing $s$ itself modulo $q$ would collapse every filtered divisor into one class.

Complementation $w=N/s$ preserves the filter because $p$ is a unit modulo $4u$ and $sw\equiv p^2\bmod4u$. Put $w+p=4uB$. Expanding gives
$$
4uAB=p(A+B)+qu.
$$
Thus modulo $q$ the partner is $B=pA/(4uA-p)$. The denominator cannot vanish since $q\nmid N$. Symmetry gives an involution on the represented classes. A fixed point satisfies $A(4uA-2p)=0$. The nonzero possibility would imply $s\equiv p\bmod q$.

For such an $s$, quadratic reciprocity gives $(s/q)=(p/q)=-1$, then $(q/s)=1$ since $q,s\equiv3\bmod4$. But $4qu^2\equiv-p^2\bmod s$ and $\gcd(p,s)=1$, so
$$
0\le (u/s)^2=(4qu^2/s)=(-p^2/s)=-1,
$$
where all parentheses in this identity denote Jacobi symbols. Hence only $A=0\bmod q$ can be fixed. Pairing the other elements proves the criterion.

## Finite checks and limits

These examples use actual positive divisors, independently of Lean. Each input $p$ is prime in a Mordell class.

| $(p,q,u)$ | $S$ | Target | Result |
|---|---|---:|---|
| $(2521,19,2)$ | $39,55,63$ | 63 | hit |
| $(362161,19,19)$ | $131,283,435$ | 283 | hit |
| $(1801,19,19)$ | $23,327,403,707$ | 1087 | miss |
| $(1801,13,1)$ | $7$ | 19 | fails if $q\equiv1\bmod4$ is allowed |
| $(5569,11,1)$ | $3,15,27$ | 19 | fails if $(q/p)=1$ is allowed |
| $(17929,55,1)$ | $7,31,63,71,199$ | 111 | fails if composite $q$ is allowed |

~~~python
from sympy import divisors, isprime, jacobi_symbol
for p,q,u in [(2521,19,2),(362161,19,19),(1801,19,19),
              (1801,13,1),(5569,11,1),(17929,55,1)]:
    assert isprime(p) and p%840 in (1,121,169,289,361,529)
    m = 4*q*u
    F = [s for s in divisors(p*p+m*u) if (s+p)%(4*u)==0]
    S = {s%m for s in F}
    assert len(S)==len({(s+p)//(4*u)%q for s in F})
    print((p,q,u), jacobi_symbol(q,p), sorted(S), -p%m)
~~~

At $p=2521$ the safe-prime test with $q=11,u=1$ misses. With $q=19,u=2$, the complementary pair $1583,4015$ gives $a=27,v=43,t=35$. Both divisors land in class 63 and count as a single support element. The criterion leaves open how to force odd cardinality at some admissible pair $(q,u)$ for each remaining $p$. It also leaves other norm multipliers, including composites, available.

## Related work checked

The December 12 Chicago scan included [Hughes's Lean involution](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean) on unit classes under negation, [Adeel's near-square parity rules](https://github.com/Adeel-19U/erdos-straus-lean/blob/62c6a467e2c50da86b65e09d205042ab1ec75b9b/optimality/Optimality/Parity.lean) on parameter valuations, [pasky's sign identities](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/BRAINSTORM/invol_sign_identities.md) on solution counts and a [GPU sieve notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_colab_gpu_sieve.ipynb). [OpenAI's reciprocal-progression challenge statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ErdosReciprocal.lean) concerns arithmetic progressions in sets with divergent reciprocal sum. The [exceptional-set estimate](https://arxiv.org/abs/2611.14167) concerns counts of inputs. None of these is imported. The new involution acts directly on the filtered norm divisor classes for an individual input.
