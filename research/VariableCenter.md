# An obstruction when the index shares a large prime with M

[Lean proof](../ESC/VariableCenter.lean) · [Reciprocal test at 31](InverseCenter.md) · [Earlier conditional obstruction](Switch.md)

Choosing a divisor of $M=(p-1)/4$ as the index supplies many factors for free. This choice **cannot always produce an opposite pair**, even when testing both rows at every such index. A finite prime below disproves that proposal. A uniform obstruction explains what happens at the growing indices without requiring any cofactor to stay prime.

## Two complementary divisors, used simultaneously

Let $M=cR$, $h=kR$, $t=4h-1$ with $R$ prime. We do not require $k\mid c$. Write
$$
C(W,U,v)=Wv+W\bigl(2Wv(U+v)\bigr)\bigl(2W(U+v)\bigr).
$$
The following implications are **checked in Lean**. An opposite pair means any two positive divisors whose sum is divisible by $t$, even if their product does not divide the row.

| A pair in this row | Necessary consequence |
|---|---|
| $(pt+1)/4$ | $t\le C(4k,c,k)$ |
| $p(p+t)/4$ | $t\le C(4k,(c+k)c,(c+k)^2)$ |

In particular, for any fixed $c$ and sufficiently large prime $R$, **every successful index $1\le h\le M$ in either row must be coprime to $R$**. Indeed $1\le k\le c$ gives only finitely many right sides. No primality of $p$ is needed.

To prove the table, the first row equals $R(tc+k)$ and the second multiplied by $k$ equals $R(t(c+k)c+(c+k)^2)$. For any input $R(tU+v)$, $v>0$, each divisor is $m$ or $Rm$ with $m\mid tU+v$. Multiply an opposite sum by $W=4k$ and use $WR\equiv1\pmod t$. After exchanging the divisors we obtain
$$t\mid am+bn,\quad m\ge n,\quad mA=nB=tU+v,\quad 1\le a,b\le W.$$
Multiplying the congruence by $A$ gives $t\mid av+bnA$. Multiplying again by $B$ gives $t\mid avB+bvA$. The first and last sums give $t\le2Wm$ and $t\le2WvB$ since $A\le B$. Thus $A\le2W(U+v)$ and $n\le2Wv(U+v)$. Substitution into the **middle** sum proves the assertion. This works even when the two divisors share all their prime factors.

## A finite failure and a conditional infinite family

Take $R_0=12377$, $p_0=24R_0+1=297049$. All eight indices $h\mid6R_0$ miss both rows, as do $4R_0$ and $5R_0$. A [dual hit](Transfer.md) exists at $i=24$, $r=4$, since $95\mid p_0+16$. This check is outside Lean.

~~~python
from sympy import divisors, isprime

R = 12377
p = 24*R+1
assert isprime(R) and isprime(p) and (p+16)%95 == 0
for h in divisors(6*R) + [4*R,5*R]:
    t = 4*h-1
    for N in (p*((p+t)//4), (p*t+1)//4):
        D = {d%t for d in divisors(N)}
        assert D.isdisjoint({-d%t for d in D})
~~~

**On paper, assuming Dickson's conjecture**, infinitely many primes $p=24R+1$ with $R$ prime have the very same misses and dual hit. The unbounded indices $kR$ with $1\le k\le6$ eventually miss by the theorem. For each remaining $h\mid6$, both $X/h=(p+t)/(4h)$ and $K/h=(pt+1)/(4h)$ are integer affine forms $1+bR$. At $R_0$ write them as $gL$ with $L$ prime.

| $h$ | $(g,L)$ for $X/h$ | $(g,L)$ for $K/h$ |
|---|---|---|
| 1 | $(721,103)$ | $(1,222787)$ |
| 2 | $(4,9283)$ | $(2,129959)$ |
| 3 | $(5,4951)$ | $(135,2017)$ |
| 6 | $(6,2063)$ | $(2048,139)$ |

Let $D=2\cdot3\cdot5\cdot7\cdot11\cdot19\cdot23$ times the product of the eight $g$ values. Set $R=R_0+Ds$. Require primality of $R,p$ and the eight quotients $L+(bD/g)s$. These are ten positive-slope affine forms with distinct roots. For each prime dividing $D$ other than 103, the constants are all units, so $s=0$ is allowed locally. At 103 just the first quotient has constant divisible by 103, and its slope $6D/721$ is a unit there. All other slopes vanish there. Take $s=1$ locally. Every remaining prime exceeds ten, and the forms have no fixed prime divisors. This proves admissibility.

Dickson now gives infinitely many simultaneous prime values. Each quotient keeps its residue modulo its $t$, since $t\mid D/g$. Thus every divisor residue in the small rows was already present at $R_0$, and $95\mid p+16$ persists. The proof uses a fixed progression for **four** small indices only. The large ones require no hypothesis on their factorization. The open problem still allows the other indices, including those coprime to $M$.

## Source checks

On December 13 I refreshed [arXiv](https://arxiv.org/abs/2611.14167v2), [the composite multiplier sieve](https://doi.org/10.5281/zenodo.25137343), [Pasky's inverse experiment](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/Z62_INVERSE.md), [Hughes's involution](https://github.com/mathdiscoveries/erdos-straus-type-ii/blob/1696f8277cde3ab04e413e061ccad378e2d65984/ErdosStrausTypeII/InvolutionLemma.lean), [Adeel's Lean repository](https://github.com/Adeel-19U/erdos-straus-lean/tree/91ef939263), [OpenAI's December 12 additions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) and [notebook listings](https://github.com/search?q=erdos-straus+language%3A%22Jupyter+Notebook%22&type=repositories). These were relevance checks. No external proof or code is assumed in the Lean file. The simultaneous-prime argument extends the local method of [Switch](Switch.md) to a different family of indices.
