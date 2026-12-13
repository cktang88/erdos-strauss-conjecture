# The five large-prime choices on a marked progression

[Source comparison](LargeG.md) · [Orientation](../ESC/LargeG.lean) · [Window](../ESC/GWindow.lean) · [Indices](../ESC/GIndex.lean) · [Experiment](Sweep.md)

The [general residue test](https://github.com/Adeel-19U/erdos-straus-lean/blob/1b8c62c7d711bc01eb3a76e5afe3fc67761d937e/optimality/Optimality/GGeneral.lean) is sufficient. Our restriction of it at a prime $q>6t$ dividing $K=(pt+1)/4$ is now in Lean. It gives no necessity claim for an arbitrary solution.

For $p\equiv1\bmod24$ and $t\equiv3\bmod4$, only the inverse orientation with $e=t$ can apply. Take $k\mid6$, $a\mid k$, $4k\mid t+1$ and $K=dkq$. A success $t\mid a+(k/a)q$ directly solves the prime. Assume [Core](../ESC/Leaves.lean), failure of the shorter fixed branch and $t\ge19$. The ordered root then has $a>1$, so only
$$
(k,a)=(2,2),(3,3),(6,2),(6,3),(6,6)
$$
remain. The linked offset $s=(4da^2+1)/t$ satisfies $s\ge t+4a$ since both offsets are $-1$ modulo $4a$. The pair $(s,t)$ is already the pair of least positive inverse residues at $g=da$ with quotient $a$. In particular there is no need to search lifts at that modulus. Further,
$$
q(t+4a-1)<ap,\qquad t(t+23)<p.
$$
[The review](reviews/GWindow.md) gives a sharper paper bound and an example outside the ordering assumption.

If $d=\ell b$, take the least residues $x=-p\bmod4\ell$, $y=x^{-1}\bmod4\ell$, $xy=4\ell c+1$ and $t=y+4\ell j$. Then
$$
t\mid a+(k/a)q\quad\Longleftrightarrow\quad
a^2b=c+xj+ti\text{ for some integer }i\ge0.
$$
Indeed $s=x+4\ell i$ and the identity follows by expansion. In the remaining branch $i\ge j$, so $a^2b\ge c+(x+y)j+4\ell j^2$.

**Lean excludes $i=0$ at $\ell=11,13,17,19$.** It would give $j=0$. The two ranges $19\le t<x<4\ell$ with residues 3 modulo 4, $4a\mid t+1$ and $4\ell a^2\mid xt-1$ imply $\ell=13,t=31,x=47$ by a kernel computation. No character test is needed. Thus $39\mid p+8$ and $p>31(31+23)$. The dual Type II test succeeds at $h=10,r=2$, violating Core. The [index review](reviews/GIndex.md) adds a congruence on $i-j$ and a local boundary control for 23.

The survey uses a larger sample than these hypotheses allow, since all its primes admit Type II. Success on 479 of 1,732 inputs and only seven marked ordered occurrences at index zero suggest using the explicit Type II failures. A count of eligible factors alone is too weak.
