# Changing the norm while retaining a divisor

[Lean](../ESC/NormSwitch.lean) · [Experiment](../scripts/norm_switch.py) · [Norm criterion](NormDivisor.md) · [Safe-prime exceptions](SafePrime.md)

## Exact reduction in Lean

Suppose $p^2+4n=rw$ and move to $du^2=n+rj$ with $j\ge0$. The new norm is $r(w+4j)$. Write $m=4du$ and assume $\gcd(p,m)=1$. By `translate`, the new target is attained exactly when

$$
a\mid r,\qquad a^2\le r,\qquad b\mid w+4j,\qquad ab\equiv-p\pmod m
$$

for some $a,b$. Split any target divisor between the two factors. If its share $a$ of $r$ exceeds $\sqrt r$, take the complementary target instead. No coprimality of the two factors is needed. For a prime $r$ only $a=1$ remains. Carrying $15$ from $n=11$ requires **two** tests, $a=1,3$. At $p=2521,d=11,u=4$ the pair of targets starts with $s=471$, divisible by 3 but not 5.

For $d,u>0$ and $p\equiv1\bmod4$, `short` proves that any success has a target $0<s<p$, even without $m<p$. Decode the smaller and larger factors into $a\le v$ with $pt+1=4dav$ and $a+v=tu$. Equality would give $t\mid2$ since $\gcd(t,a)=1$, contradicting $t\equiv3\bmod4$. Thus $st=4da^2+1<pt$. In particular $m<2p$ is necessary. All four theorems use only the standard three axioms.

## The limits of varying $u$

Run `python3 scripts/norm_switch.py` with SymPy. For all 68 [sample misses](SafePrime.md) at $(11,1)$ the script tries every $1<u<p/44$ with $d=11$. Retaining $r\mid15$ means $u^2\equiv1\bmod r$.

| Common divisor required | Inputs rescued |
|---|---:|
| 1 | 68 |
| 3 | 68 |
| 5 | 61 |
| 15 | 56 |

With 15 retained, 10 inputs work only with $a=1$, 12 only with $a=3$, and 34 with both. The remaining 12 have successes with $u=1$ and a nonresidue $d\equiv11\bmod15$ no larger than 4061.

**Counterexample to the fixed coefficient extension.** Take $P=38523601$, a prime in the same filters with $P\equiv361\bmod840$ and $P\equiv17\bmod44$. Here
$$P^2+44=3^2\cdot5\cdot181\cdot4229\cdot43084889$$
gives the list $(3,5,5)$ after removing 15 and discarding the factor congruent to 1. For $d=11$, **every** $u>0$ coprime to $P$ fails, even allowing $44u\ge P$. By the checked bound it suffices to test $1\le u\le1751072$ and $0<s<P$ in the progression $s\equiv-P\bmod44u$. The finite enumeration is Python, not a Lean certificate. Changing to $d=71,u=1$ retains 15 and works with $s=14915$. Both Type II branches succeed at index 5 with divisor 5. Thus $P$ does not satisfy Core.

## An obstruction to an argument from large radicals alone

The following **conditional paper argument** assumes [Schinzel's hypothesis H](https://doi.org/10.4064/aa-4-3-185-208), independently of GRH and the [moving-form claim](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L174-L197). The local admissibility calculation itself is unconditional.

Fix any finite list of pairs $(d,u)$ with $d,u>0$, $P\nmid du$, $(d/P)=-1$ and a norm miss at $P$. This includes **any finite set** of $d=11$ and $P\nmid u$, or $d=11a^2$ and $P\nmid au$ since the modulus for $(11a^2,u)$ is a multiple of that for $(11,au)$. In particular one may keep 15 throughout by choosing $au\equiv1\bmod15$.

There are conditionally infinitely many primes $p$ in the same sample filters with every listed norm still missing, all $4du<p$ and
$$
\operatorname{rad}(p^2+4du^2)\gg_{\rm list} p^2
$$
for every pair. To see this, retain one quadratic for each distinct $n=du^2$ and let $k$ count them. Set $F_n=P^2+4n$ and $D_t=P+t$ for $t=3,7,11,15$. Choose $M$ prime to $P$ divisible by 840, every $4du F_n$, every $tD_t$, and every prime up to $2k+5$ except $P$. With $p=P+MX$ ask for simultaneous prime values of

$$
p,\qquad (p+t)/D_t,\qquad (p^2+4n)/F_n.
$$

These distinct positive-leading integer polynomials are irreducible over the rationals. No prime divides their product identically on integer arguments. At primes dividing $M$ take $X=0$. At $P$ choose $p\equiv1\bmod P$, since $-4n$ is a nonresidue there and $1+t<P$. At every other prime the total degree $2k+5$ bounds the number of roots. This proves admissibility and primitivity.

Hypothesis H now supplies arbitrarily large $p$. Each new prime quotient is 1 modulo the corresponding $t$ or $4du$, so the divisor residues of $((p+t)/4)^2$ modulo $t$ and of the norms modulo $4du$ are unchanged. This preserves both the early exclusions used in the script and the norm failures. Quadratic reciprocity preserves the prescribed signs. Each quadratic quotient alone gives the radical bound. Hence even the stronger size $\gg p^2$ is compatible, under H, with simultaneous failure on these fixed lists. This says nothing about all coefficients, all Type II failures, or lists growing with $p$.

The [Adeel Lean project](https://github.com/Adeel-19U/erdos-straus-lean/tree/62c6a467e2c50da86b65e09d205042ab1ec75b9b), [AI campaign](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a) and [notebook](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb) were checked for adjacent work. No external code or theorem enters the Lean proof.
