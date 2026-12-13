# Sparse places and finite nonresidue data

**Paper review, December 12, 2026 Chicago.** The proposed obstruction passes. The core concerns the two unbounded families in [PointwiseMoment](../PointwiseMoment.md). The extensions below use a prior seven-family counting argument, which I checked separately. No model-theoretic or external Lean result is assumed.

## Core claim

Let $S$ be any set of primes above 7. For $\ell\in S$, independently sample $x_\ell$ with Haar law conditioned on nonsquare reduction modulo $\ell$. Elsewhere set the coordinate to 1. If $\sum_{\ell\in S}\ell^{-1/8}$ is sufficiently small, the probability of missing **every** dual and inverse congruence is positive, even for infinite $S$.

Write $z$ for this profile. The active part $R$ of a modulus is its entire factor supported on $S$, with multiplicities. Retain the congruence $z=1$ on the rest. Fixing a residue modulo $R$ costs at most $2^{\omega(R)}/\varphi(R)=R^{-1+o(1)}$. Count possible residues with repetitions as follows.

* Dual. Write $i=abd$ and the chosen divisor of $i^2$ as $a^2d$. At each prime of exponent $j$ in $i$, for divisor exponent $k$ take exponents $\lfloor k/2\rfloor,k\bmod 2$ in $a,d$ and put the rest in $b$. The label is $a+bz=0\bmod q$, $q=4abd-1$, since $b$ is a unit. The gcd of $q$ and $a+b$ equals $q/R$. Indeed all retained prime powers divide $a+b$ and no active prime dividing $q$ can divide $a+b$, since that would force $z=1$ modulo it. Hence $nq=R(a+b)$ for some positive $n$. The [second count](Switch.md#strengthening-the-second-counting-bound) gives $R^{2/3+o(1)}$ tuples. Its argument uses only positivity of $R$ despite the prime-power notation there. Each tuple fixes one class.
* Inverse. Put $4ad=mR$, $a=nA$, $d=D(R/A)$ with $A$ the active part of $a$ and $m=4nD$. If $st=4a^2d+1$ and $z=-s\bmod 4ad$, then $s=t=-1\bmod m$. Write $s=mu-1,t=mv-1$. Substitution gives $4nDuv=RAn+u+v$. The [first count](Switch.md#strengthening-the-first-counting-bound) at $RA$ yields at most $R^{4/5+o(1)}$ tuples including the divisor choices $A\mid R$. Each fixes the residue via $s$.

At $R=1$ the dual case is excluded by $4abd-1>a+b$ and the inverse case by $4nDuv>n+u+v$. For any fixed $0<\beta<1/5$, absorb the divisor losses to bound the total hit probability by
$$
 C_\beta\sum_{\substack{R>1\\\operatorname{supp}R\subseteq S}}R^{-\beta}
 = C_\beta\left(\prod_{\ell\in S}(1-\ell^{-\beta})^{-1}-1\right).
$$
By taking logs this is $O_\beta(\sum_{\ell\in S}\ell^{-\beta})$ when the sum is sufficiently small. The stated choice $\beta=1/8$ works. Mere convergence does not give a small upper bound for an unmodified set.

## Extensions and attribution

**Simultaneous resets.** The same samples work with positive probability for every $U\subseteq S$ at once, setting $z_\ell=x_\ell$ on $U$ and 1 elsewhere. Define $R$ using $U$ in the counting proof. A hit implies a projected residue event involving only the sampled coordinates over $R$. All such events for any $U$ lie in the same countable list above, since the count discards support restrictions after the split. The event of a hit for some $U$ is measurable as well, since each label reads only finitely many coordinates. No sum over uncountably many supports is needed.

**Seven families.** The key prior argument is [Pasky's compressed-modulus lemma](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_NONSQUARE_PROFILE.md#L17-L38), also used in the [sparse-prime construction](https://github.com/pasky/erdos-straus/blob/5ac2b318075612a3163cf7a7c0529281619fdb9a/LOGIC_UNIVERSAL_NR_AUDIT.md#L34-L64). The fixed-$S$ statement with simultaneous resets is a direct consequence of that count. Here is my check using the labels of [Kastoris, Table 1](https://doi.org/10.5281/zenodo.24733277). The core already covers II2 and, since $z=1\bmod 4$, I1. For the other cases remove active factors from each modulus block, always retaining the initial 4.

* I4 and II1 have $a=Ax,b=By,R=AB$. Both $ez=-1$ and $z=-e$ on the retained block imply $e=4xyu-1$. With $w=(a+b)/e$ one gets $4xyuw=Ax+By+w$.
* I2 has $a=Ax,c=By,f=Ff',R=ABF$. Then $f=4xyu-1$ and $f'\mid a+c$ by $az=-c\bmod f$. With $w=(a+c)/f'$ one gets $4xyuw=FAx+FBy+w$.
* I3 and II3 use $c=Cx,d=Dy,f=Ff',R=CDF$, renaming $a,e$ as $c,f$ for II3. Both give $f=4xyu-1$ and $f'\mid 1+4c^2d$. For I3 the retained root is 1 modulo $f'$. For II3 reduce $-4c^2d-f$ on the two coprime blocks. Put $J=C^2D$. The identity $u(1+4c^2d)-Jxf=u+Jx$ makes $w=(u+Jx)/f'$ integral. Thus $4xyuw=Fu+FJx+w$, with $F^2J=R^2/D$.

These equations have form $4xyzd=Lx+My+Hz$ after renaming variables, with any two coefficient slots having product at most $R^2$. At $R=1$ positivity excludes equality. Permute the summands so $Lx\ge My\ge Hz$. Then $yzd\le3L/4$, and $e=4yzd-L$ satisfies $0<ex\le2My$. Therefore
$$
e^2(zd)(xz)(xd)=(ex)^2(zd)^2\ll R^4.
$$
One of $e,zd,xz,xd$ is $O(R^{4/5})$. Fixing $e$ fixes $yzd$ and each split recovers $x$. For the pairs, split the product and use respectively
$$
\begin{aligned}
(4zd x-M)(4zd y-L)&=LM+4zd Hz,\\
(4xz d-M)y&=Lx+Hz,\\
(4xd y-H)(4xd z-M)&=MH+4xd Lx.
\end{aligned}
$$
All targets are positive and polynomially bounded since $x\le2My$ and $L,M,H\le R^2$. Each choice costs $R^{o(1)}$ factorizations, as do the original splits of $R$. The original parameters are recovered and I3 has at most $2^{\omega(F)}$ unit roots on the active odd factor by simple lifting. This proves the same union bound for all seven families.

By [Elsholtz–Tao, Proposition 1.9 and §10](https://arxiv.org/html/1107.1010v6#S10) and Kastoris Lemma 2.1 this also excludes every primitive polynomially solvable cylinder. The classification gives a finite cover of its sufficiently large prime representatives. A profinite unit missed by that cover but inside the cylinder would give arbitrarily large such primes missed by it, via Dirichlet at the combined modulus. This step needs neither a single covering class nor an ordinary prime that is a unit at its own place.

## What this rules out

Kastoris Theorem 1.1 gives the sharper single-place bound $O_\epsilon(q^{-2/5+\epsilon})$ on the covered measure, also up to a constant after conditioning on nonsquares. Corollary 1.3 fixes a least nonresidue and a class modulo it. Theorem 1.4 treats finite sets at bounded levels. The argument above handles mixed moduli to all depths on sufficiently sparse supports. It makes no priority claim over the prior compressed-modulus work.

For **any** finite nonempty $q_1<\cdots<q_k$ chosen from such $S$, reset to this subset. Fix any finite list of polynomial cylinders and any finite additional congruence data matching that profile. Impose its residues at their combined modulus, at 840, and at all primes through $q_k$. Dirichlet gives arbitrarily large primes $p$ meeting these conditions and missing the list. By reciprocity and $p\equiv1\bmod 8$, the first $k$ **prime** quadratic nonresidues modulo $p$ are exactly the $q_i$, with least positive nonresidue $q_1$ by multiplicativity. The selected residues at these primes come from the surviving sample and cannot be specified arbitrarily.

Consequently no finite menu determined by such a prefix, even with finitely many additional residue queries, can work uniformly. A procedure making adaptive finite residue queries that terminates on this profile with a finite menu also fails on ordinary primes following the same finite transcript. A procedure guaranteed to terminate only on actual primes remains possible, as do arguments using the size or factorization of expressions involving $p$. In fact one can insist these example primes are **solvable**. At a fresh prime $r\equiv3\bmod4$ impose $p=-1\bmod r$ and use the dual label $i=(r+1)/4$ with divisor $i$. This is a new condition beyond the prescribed finite transcript.

As a check on the probability model, if the reciprocal sum over $\ell\in S$ with $\ell\equiv3\bmod4$ diverges, the independent events $x_\ell=-1\bmod\ell$ have probabilities $2/(\ell-1)$ and yield infinitely many dual hits almost surely. For an actual prime $p$ this test requires $\ell\mid p+1$. A positive result still needs control of the arithmetic dependence on $p$.

The live refresh also checked arXiv, OpenAlex, [Adeel's Lean revision](https://github.com/Adeel-19U/erdos-straus-lean/commit/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [Wang's AI archive](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d) and the [finite notebook](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420). These checks used source text only.
