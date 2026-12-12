# Moving a Type I divisor to another pair

[Lean proofs](../ESC/Transport.lean) · [Same-pair exchange](Linear.md) · [Open problem](Pointwise.md)

**Result.** At a fixed successful Type I offset, one can sometimes lower the coefficient product or produce Type II at a different pair. This works at 815809 where the original pair has no Type II divisor. A local descent can also stop above the minimum, as at 12721. These arguments require a starting witness, so the existence question remains open.

## A move that keeps the offset

Take a prime $p$, $0<s<p$, and a Type I witness $(U,A,D)$ with

$$
s+p=4UAD,\qquad s\mid Ap+U.
$$

Write $U=ur$, $A=at$, $D=dbc$. Replace $(U,A,D)$ by $(ub,ac,drt)$, preserving the first equation. When $rc\equiv tb\pmod s$, the second equation survives too. Indeed

$$
t(acp+ub)\equiv c(atp+ur)\equiv0\pmod s,
$$

and $t$ is coprime to $s$ because $t\mid s+p$ and $s<p$. This is `move`. The pair product decreases exactly when $bc<rt$. If instead $rc\equiv-tb$, both $rc$ and $tb$ divide $x=(p+s)/4$. The divisor $uad(rc)^2\mid x^2$ gives $s\mid x+uad(rc)^2$. Thus `opposite` forces `QuickII` at a third-residual prime.

Even the positive sign can produce Type II. If $(ub)(ac)\mid M=(p-1)/4$, then $4(ub)(ac)$ divides both $s+p$ and $p-1$, hence $s+1$. This is `escape`.

### Escaping a pair with no Type II divisor

At $p=815809$, take $s=143$ and $(U,A,D)=(2,191,534)$. The form $191p+2=11\cdot13^2\cdot79\cdot1061$ has **no** divisor congruent to $-1$ modulo $1528$. Lean checks every divisor in `blocked_815809`. Take $(r,t,b,c)=(1,191,3,1)$. Then $rc=1\equiv573=tb\pmod{143}$. The new pair $(6,1)$ works in both branches since $143\mid p+6$ and $24\mid143+1,143+p$. See `transfer_815809`.

The two linear branches keep the same **divisor**, but the Type II first-denominator offset changes. In [the dual search](Transfer.md), the Type II certificate has $h=36$, $r=216$, $4h-1=143$. Its fixed offset is $(815809+4\cdot216)/143=5711$. Direct enumeration gives no Type II completion at fixed offset 143.

## What a minimum must look like

Choosing $b=c=1$ simply removes two factors. Theorem `minimum` selects a least product at this offset, over all positive pairs satisfying the two equations. At the resulting $(u,a)$,

$$
r\mid u,\quad t\mid a,\quad r\equiv t\pmod s
\quad\Longrightarrow\quad r=t=1.
$$

Any other coincidence would give a strictly smaller product. This implies coprimality by taking $r=t$. It also controls multiplicities. Write $D_s(x)$ for the set of residues of divisors of $x$ and $\Omega$ for the number of prime factors counted with multiplicity. Then `chain_bound` gives

$$
\Omega(u)+\Omega(a)+1\le |D_s(x)|.
$$

To see this, arrange the prime factors of $u$ in any order and take successive partial products starting at 1. A repeated residue would give a nontrivial divisor congruent to 1 by cancellation. The analogous chain for $a$ meets the first only at 1. Under the [sparsity assumptions](Pointwise.md) the right side is at most $\varphi(s)/2$ since $D_s(x)\subseteq D_s(px)$.

## A barrier even for different pairs

If two pairs $(U,A)$ and $(u,a)$ share a divisor $s$ of their linear forms, then $Ua\equiv Au\pmod s$. If $(U,A)$ is coprime and $ua<UA$, `pair_gap` forces

$$
s\le\max(Ua,Au).
$$

Otherwise the congruence gives equality of integers, implying $U\mid u$ and $A\mid a$. In particular the local move above cannot decrease the product when $\max(U,A)D<s$. The removed factors $r,t$ are coprime, and both cross products $rc,tb$ are below $s$, contradicting `gap`.

For $p=12721$, $s=383$, the pair $(28,9)$ has $D=13$ and $28\cdot13=364<383$. No local move decreases its product. Yet $(1,14)$ also works, since $14p+1=383\cdot465$ and $14\mid3276=x$. This change reuses a factor of 2 from the old first coordinate in the new second coordinate. Its cross product $28\cdot14=392$ clears the required threshold. Neither pair admits Type II on its own linear form. This example rules out reaching the minimum by repeatedly removing factors and drawing replacements solely from the current $D$.

## Comparisons

The December 12, 2026 UTC refresh included arXiv search and GitHub revisions. [Dahan, Lemma 4.1](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex) uses distinct congruence roots for bounded coprime pairs. Here the determinant compares the actual asymmetric products and the replacement factors. [The cross-shift archive](https://github.com/linsen69/erdos-straus-cross-shift/tree/988ce4e1df43a880c86da108c748172ec165fb52) describes a finite rank that may stop at a miss. [Pasky's transport notes](https://github.com/pasky/erdos-straus/blob/47629cb612e0859e19aa919e531e8149d5bf2e87/TRANSPORT_LAW.md) study a different transformation of the sign condition. The scan also checked the current [Lean congruences](https://github.com/Adeel-19U/erdos-straus-lean/blob/6c7e053153ba8e71600b82f01b77ad9830844cfa/ErdosStraus/Congruence.lean) and [Kaggle notebook revision](https://github.com/Tne-max/erdos-straus-solver/blob/8184c788e52f606e793a742729b0d5e74fca3420/erdos_hot_corridor_kaggle.ipynb). No external theorem or empirical search is assumed in Lean.
