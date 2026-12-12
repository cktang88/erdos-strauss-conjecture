# The short pair problem

[PairBound.lean](../ESC/PairBound.lean) · [UnitSquare.lean](../ESC/UnitSquare.lean) · [Focus.lean](../ESC/Focus.lean) · [Endpoints.lean](../ESC/Endpoints.lean)

**Open step.** Write $p=4M+1$ for a prime. Suppose the following hold.

1. No denominator with a positive offset $t=4x-p\le16$ works. The [four exact tests](Fifteen.md) define this condition, `FourthResidual`.
2. Both [Type II tests](Remaining.md) fail throughout $1\le i$, $3i^2\le M$. The [third row](TwoShift.md) permits a different allocation of the search. It gives an equivalent test when its cutoff inequality holds.
3. The two necessary cardinality bounds below hold at every candidate offset. This is `Sparse`.

Can we always find positive $u,a,s$ such that

$$
\gcd(u,a)=1,\qquad 22ua<p,\qquad ua\nmid M,
$$

$$
19\le s<p,\qquad s\mid ap+u,\qquad 4ua\mid s+p\;?
$$

This is [`ESC.Pointwise`](../ESC/PairBound.lean). The universal statement is equivalent to the rational conjecture. Even under the first two conditions alone, the **individual** test is equivalent to solvability at $p$. A counterexample to the conjecture exists if and only if some prime satisfies all three conditions and the pair search is empty. There is no known example here where the first two conditions both hold.

## Recovering a solution

Put $d=(s+p)/(4ua)$, $v=(ap+u)/s$. Then $4uadv=ap+u+pv$ gives

$$
(x,y,z)=(dau,duv,pdav),\qquad 4/p=1/x+1/y+1/z.
$$

The reverse direction starts with [the two prime branches](TypeII.md). Full Type II failure leaves a Type I witness. [Linear.reduced_iff](../ESC/Linear.lean) divides the coefficients by their gcd and shows that no $t\mid s$ and $z\mid v$ satisfy $t\equiv pz\pmod{4ua}$. Otherwise the divisor $(s/t)z$ would give Type II at the same pair. Taking $t=z=1$ excludes $ua\mid M$. The denominator $dau$ has offset $s\equiv3\pmod4$, so the first four failures give $s\ge19$.

## Why 22, and when 58 applies

Since $s<p$ and $p$ is prime, $s$ is coprime to $u\mid s+p$. From $s(v+a)=u(4a^2d+1)$ we can cancel $u$ in the divisibility by $s$. Thus $s\mid4a^2d+1$, and the [character argument](Remaining.md) gives $J(d,p)=-1$. This $d$ need not be squarefree or the exact gcd of the denominators.

If all positive integers below $L$ have symbol 1, then $d\ge L$ and

$$2Lua\le2dua=(p+s)/2<p.$$

The six Mordell classes give symbol 1 for $2,3,5,7$, hence for $1$ through $10$ by multiplication. This proves the uniform bound with $L=11$. At $p=679681$ a [checked example](reviews/PairBound.md) has $22ua<p<23ua$. That example has a Type II solution. It limits a statement about every individual Type I pair under the residue assumptions.

For the [Salez G7 statement](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/Challenge.lean#L158), the first excluded family is the unit squares modulo

$$892371480=8\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23.$$

On that family, every odd prime below 29 divides the modulus and sees $p$ as a nonzero square. Reciprocity, $p\equiv1\pmod8$ and multiplicativity give $L=29$. Theorem `sol_iff_g7_pair` replaces 22 by **58** there. It assumes membership in this family explicitly. It does not import the external sieve, cover its separate exclusion list, or prove that these pairs exist.

## The two cardinality bounds

For $0<t<p$, $p+t=4x$ and $\gcd(t,px)=1$, let $D_t(b)$ be the residues modulo $t$ of all divisors of $b$. Set $A=D_t(x)$ and $U=D_t(px)$. If the offset fails, $U$ has no opposite residues. Therefore

$$
2|U|\le\varphi(t),\qquad
p^j\equiv-1\pmod t,\ j\ge1\quad\Longrightarrow\quad j|A|\le(j-1)|U|.
$$

The first bound is [the support estimate](Saturation.md). For the second, $A$ and $pA$ are contained in $U$. Each multiplication by $p$ introduces at most $|U\setminus A|$ additional residues outside $A$. But $p^{j-1}A$ is already disjoint from $A$, since one more multiplication would put opposite residues in $U$. As multiplication by $p$ is injective, $|A|\le(j-1)|U\setminus A|$. This proves [rotation_growth](../ESC/Rotation.lean).

At $(p,t)=(1201,11)$ both inequalities are sharp. At $(406561,31)$, $|A|=|U|=10$ and $p^5\equiv-1$. The second inequality would require $50\le40$, so this offset works. At $p=944329$ **all** 236,082 offsets obey both bounds and 64 nevertheless work. This last check is computational. Run `python3 scripts/rotation.py` to reproduce it.

[Review of the growth argument](reviews/Focus.md) · [Review of the endpoint and experiments](reviews/Endpoints.md) · [Review of the pair bound](reviews/PairBound.md) · [Review of G7](reviews/UnitSquare.md)
