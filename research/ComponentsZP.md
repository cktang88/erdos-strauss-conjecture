# Effective Zilber–Pink on the two divisor progressions

**Decision.** In the natural normalized torus, every trial misses every proper optimal locus. There is a stronger arithmetic conclusion. **If QuickII fails, every successful reflected trial has multiplicative rank four**, the full ambient rank. Any approach forcing one extra exact monomial relation on those four coordinates would force Type II instead. Both statements are proved below on paper. The second one uses Catalan's theorem. Neither assumes the OpenAI preprint.

## Which component was tested

The [December release manuscript, definitions and Theorems 1.1–1.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L187-L247) measures defect by special-closure dimension minus dimension. The Lean [Optimal comparison](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L105-L127) requires strict improvement against **every** larger irreducible relatively closed set. The [degree and listing interfaces](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L934-L980) need respectively a mixed Shimura realization with fixed projective immersion, and a connected canonical model with algebraic immersion and encoded input. I inspected these signatures without building the external project. Work directly in the toric version with torsion translates of connected subtori as special sets. Even a perfect list of optima in that version cannot select these trials.

## The incidence variety

Take a Mordell prime $p$, prime nonresidue $q$, $A=4q$, $p+s=AW$, $0<s<p$, and $r\mid W^2$. Define $v=W^2/r$ and $t=(Ar+1)/s$ in the positive rationals. A [reflected hit](NormRotation.md) means $t$ is integral. Its two complementary divisibility tests are equivalent since $v(Ar+1)=(p+s)W+v$ and $(v,s)=1$.

Use the four coordinates
$$
x=s/p,\qquad y=AW/p,\qquad z=Ar,\qquad w=st.
$$
The normalized variety $Y=C\times C$ has $C=\{(x,y):y=1+x\}\subset\mathbb G_m^2$. The raw torus with coordinates $p,A,W,s,r,v,t$ and relation $rv=W^2$ is monomially isomorphic to the torus with coordinates $p,A,x,y,z,w$. Indeed $s=px$, $W=py/A$, $r=z/A$, $t=w/s$, $v=W^2/r$. The incidence equations give $\mathbb G_m^2\times Y$ when $p,A$ are free.

The special closure of $Y$ is the full four-torus. No nonconstant Laurent monomial in $x,1+x,z,1+z$ is constant, by orders at $x=0,-1$ and $z=0,-1$. Hence $\delta(Y)=2$. A proper optimum in $Y$ has dimension at most 1 and defect at most 1, so its special closure has dimension at most 2.

But at every trial $x,y,z$ are multiplicatively independent. Indeed $s\equiv3\bmod4$, $(s,AW)=1$, $(s,z)=1$ and $p\nmid z$ since $r\mid W^2$. A prime of $s$ kills the exponent of $x$ in a relation, $p$ kills that of $y$, and $z>1$ finishes. The special closure of the point has dimension at least 3 by the character lattice of the torus. Thus no proper optimum contains it.

Keeping $p,A$ free cannot help. For any irreducible closed $Z\subseteq\mathbb G_m^2\times Y$, let $B$ be its projected closure in $Y$. Projecting the special closure of $Z$ gives the special closure of $B$ by minimality and pullback. The dimension of a fiber of this torus map on special closures is at least $\dim Z-\dim B$ by the generic fiber dimension theorem. Therefore $\delta(Z)\ge\delta(B)=\delta(\mathbb G_m^2\times B)$. An optimum must equal that full inverse image, and its projection must be optimal.

## A rank drop forces Type II on a hit

Suppose $s\mid w$ and $w^L=x^i y^j z^k$ for integers $L>0,i,j,k$. The first three coordinates are independent, so this covers every possible rank drop. Primes of $s$ give $i>0$ and $p$ gives $-i-j\ge0$. Thus $j<0$. The supports of $AW$ and $z$ coincide because $z=Ar$ divides $(AW)^2$ and every prime of $AW$ must be canceled on the right. At such primes $w=z+1$ is a unit. Hence $(AW)^{-j}=z^k$ with $k>0$, leaving
$$
w^L=s^i p^{-i-j}.
$$
Write $AW=c^m,\ z=c^\ell$ with integers $c>1$, $m,\ell>0$, using proportional valuation vectors. Since $w\le AW^2+1< p^2$ (here $A\ge44$), the exponent $\alpha$ of $p$ in $w$ is 0 or 1. The last equation similarly gives $s=H^a,\ w=p^\alpha H^b$ with $H>1$ and $a,b>0$. Since $s\equiv3$ and $w,p\equiv1\bmod4$, $H\equiv3\bmod4$, $a$ is odd and $b$ is even.

* If $\alpha=1$, reduce modulo $q$. We have $p\equiv-H^a$ and $1\equiv-H^{a+b}$. Thus $(-H)^{a+b}\equiv1$. An element of odd order is a square, so $p\equiv(-H)^a$ is a square modulo $q$. This contradicts reciprocity and the chosen sign of $q$.
* If $\alpha=0$, then $c^\ell+1=H^b$ is a square. By [Mihăilescu's theorem](https://doi.org/10.1515/crll.2004.048), $\ell>1$ would require $c^\ell=8$, impossible since $z\ge44$. So $z=c$ is divisible by 4. For $m=1$ this gives $s\mid AW+1$, hence $s\mid p+1$. Since $4\mid s+1$, [Linear.quick_of_divisor](../ESC/Linear.lean#L46-L53) applies at $a=u=1$. For $m>1$ take $X=(p+s)/4=c^m/4$ and $R=Xc$. Then $c\mid X$, $R\mid X^2$ and $s\mid X+R$. This is [the fixed Type II test](../ESC/Transfer.lean#L165-L186) at $j=(s+1)/4\le(p-1)/4$.

The exclusion matters. At $p=15744961\equiv1\bmod840$, $q=31$, $s=t=63$, $W=126976$, $r=32$, one has $AW=3968^2$, $z=3968$, $w=63^2$, hence $x^2 z^4=y^2w$. Trial division through $3968$ checks primality, and $p\equiv-1\bmod31$ gives the negative sign. QuickII already succeeds at index 4 with fixed divisor 26.

**Implication for the queue.** Retain congruences or integrality in any alternative encoding. A method creating rank deficiency in this normalized torus must prove the Type II branch itself. The obstruction concerns these coordinates and this special-set convention. It leaves open arithmetic constructions of full-rank hits.

## Scan

December 13, 2026. The official [revision](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) still led the release. The adjacent arXiv search returned [Pink and mixed Hybrid for abelian varieties](https://arxiv.org/abs/2612.15064v1), which has a different ambient problem. I checked GitHub project and notebook listings including [Adeel's new Erdős 7 commit](https://github.com/Adeel-19U/erdos-straus-lean/commit/2262b40fa6d9f7d8e18a941099fba6ddb89e4590), [Pasky](https://github.com/pasky/erdos-straus/commit/5ac2b318075612a3163cf7a7c0529281619fdb9a) and the [solver](https://github.com/Tne-max/erdos-straus-solver/commit/8184c788e52f606e793a742729b0d5e74fca3420). The specific Lean and Jupyter repository queries on Zilber–Pink returned no hits. OpenAlex and Google were rate limited.
