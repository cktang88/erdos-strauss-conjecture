# Exchanging divisors between Type I and Type II

[Lean declarations](../ESC/Linear.lean) · [Open implication](Remaining.md) · [Two short rows](Transfer.md)

For a residual prime $p=4M+1$, suppose a Type I factorization is given,

$$
sv=ap+u,\qquad m=4ua,\qquad m\mid s+p,\qquad 0<s<p.
$$

At this particular pair $(u,a)$, there is a Type II witness **if and only if**

$$
\{t\bmod m:t\mid s\}\ \cap\ \{pz\bmod m:z\mid v\}\ne\varnothing.
$$

No primality or squarefreeness condition on the divisors is needed. The equivalence is local to the pair. Under failure of both short Type II rows, the two residue sets must be disjoint for **every** Type I witness.

## Proof and normalization

Write $s=bt$. If $t\equiv pz\pmod m$ with $z\mid v$, then $y=bz$ divides $sv$ and

$$
t(y+1)=sz+t\equiv-pz+t\equiv0\pmod m.
$$

Since $\gcd(s,m)=1$ by primality of $p$ and $0<s<p$, cancel $t$. Then $y\equiv-1\pmod m$, the Type II test. Conversely any successful $y\mid sv$ can be split as $bz$ with $b\mid s$ and $z\mid v$. Taking $s=bt$ gives the congruence back. This is `exchange_iff`. Theorems `quick_of_divisor` and `separated` apply the two-row transfer.

One can first **reduce the pair to coprime terms**. Start with a squarefree hit $(d,A,s)$ and write $s+p=4AUd$. Take $g=\gcd(U,A)$ and $(u,a)=(U/g,A/g)$. Then

$$
s+p=4ua(g^2d),\qquad a(s+p)+u=u(4A^2d+1).
$$

The second identity gives $s\mid ap+u$. The common coefficient $g^2d$ can now have square factors. In particular the exchange test must also fail at this smaller modulus, with $v=(ap+u)/s$. Substituting $t=z=1$ shows $ua\nmid M$. Thus every product dividing the quarter index can be omitted. For example, if $M$ is divisible by all integers up to $L$, no pair with $ua\le L$ remains.

Theorem `reduced_iff` proves that under failure of `QuickII M`, a squarefree hit is equivalent to such a coprime pair and factorization with $15\le s<p$, $ua\nmid M$ and disjoint residues. The reverse direction uses the original Type I reconstruction and squarefree reduction. This leaves the existence step open. In particular the exchange argument starts with a factorization and gives no way to force one. The cancellation only requires $\gcd(s,p)=1$, so this argument alone cannot distinguish a prime from a square coprime to the shift.

## Tests of the converse

* At $p=2521$, $(u,a)=(4,3)$ gives $23\cdot329=3p+4$ with $m=48$. The divisors of $23$ have residues $1,23$. Multiplying the divisors $1,7,47,329$ of $329$ by $p$ gives residues $25,31,23,17$. The unique intersection uses $t=23,z=47$, giving $y=47$. Checking only exchanges with one divisor equal to one would miss it.
* At $p=1201$, $(u,a)=(18,1)$ gives $23\cdot53=p+18$ with $m=72$. The residues are $\{1,23\}$ and $\{49,5\}$. This pair admits no exchange. Yet $(u,a)=(6,1)$ gives $71\mid p+6$ and $24\mid71+1$. Disjointness for one pair cannot rule out Type II at that prime.

The two Lean examples check the exhibited exchange and the absence of an exchange at the second pair. The small residue lists above also show uniqueness in the first case.

## Sources checked December 12, 2026 UTC

[Dahan, §§2–3](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2611.08717v1_composite_witness_sieves.tex) studies cofactor involutions and simultaneous avoidance on linear forms. [Jiang’s withdrawn preprint](https://arxiv.org/abs/2609.09204v2) discussed Type I and II divisor classes for fixed denominators. [Hughes](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/DefsAndBranches.lean) formalizes the fixed-shift branches and [Adeel-19U](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/ErdosStraus/Congruence.lean) formalizes sufficient congruences. These are related perspectives. The local Lean proofs use only project imports.
