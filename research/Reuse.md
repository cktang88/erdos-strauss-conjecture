# A missing factor 2 does not supply a bounded change of mark

[Lean](../ESC/Reuse.lean) · [Exchange criterion](Exchange.md#what-a-change-of-ordered-factors-can-buy) · [Earlier progression construction](FirstPair.md)

**Checked statement.** Fix any bound $B$. For arbitrarily large primes $p\equiv1\pmod{840}$ there is a short Type I mark $(4,1)$ at $s=4j-1<p$, with $s\mid p+4$, $16\mid s+p$ and $j\equiv2\pmod4$. Its reduced product 4 lacks just one factor 2 at $j$. For every positive multiplier $t$ and every $0\le c\le B$, a direct pair at $J=tj+c$ satisfies
$$
xy\mid J,\qquad 4J-1\mid x+py,\qquad x,y>0
\quad\Longrightarrow\quad \max(x,y)>B.
$$
This is `Reuse.unbounded`. In particular it covers the repair $J=2j$ even with arbitrary bounded replacement pairs, and the nearby rows $j+1,\ldots,j+B$. There is no upper bound imposed on $4J-1$.

**Link to the auxiliary route, on paper.** Write $M=(p-1)/4$, $X=M+j$. Then $4\mid X$ and $M\equiv2\pmod4$. Take $D=\gcd(M,X/4)$, $w=M/D$, $u=j/D$, $L=X/(4D)$, $n=A=1$. These are integers with $\gcd(L,w)=1$ and $w+u=4L$, so $k=4$. Since $16D(u+L)=5s+p+4$ and $4Du=s+1$, the mark $s\mid u+L$ follows by cancellation. Taking $(u+L)/s$ for the second index gives exactly an [Exchange.Route](../ESC/Exchange.lean).

**Proof.** Set $v=1680B+11$. Choose a prime $p$ arbitrarily far in the progression $535v-4\pmod{1680v}$. Its residue is 841 modulo 1680 and coprime to $v$. Write $p+4=sv$. Then $s\equiv7\pmod{16}$ and we can take $s>((1+4B)v+4)B$. At the new row put $\delta=t-1+4c$, $S=4J-1=ts+\delta$. A direct hit requires
$$
tx\equiv(4t+\delta v)y\pmod S.
$$
If both entries are bounded by $B$, both sides lie in $[0,S)$, forcing equality. For $\delta>0$, $t\le2\delta$ and $v>2B$ give a contradiction. For $\delta=0$ we are at the original row and $x=4y$ would imply $4\mid j$. This proves the uniform obstruction in `Reuse.blocked`.

**Signed shifts, on paper only.** One can also allow $-B\le c\le B$. For $B\ge1$ choose $v$ prime, $v\equiv11\pmod{1680}$ and $v>(4B+2)(B+4)$ by Dirichlet, then choose $p$ as above so that $s>2((1+4B)v+4)B+8B$. Both sides now have absolute value strictly below $S/2$, hence are equal. For $\delta<0$, $t\le4B$ makes the right side negative. For $\delta>0$, $t\le(4B+2)\delta$ rules out equality. If $\delta=0$, then $t\le4B+1$, $x=4y$ and $ts\mid svy$ imply $t\mid y$ since $v$ is a larger prime. But $y\mid J$ and $4J=ts+1$ force $t=1$, again impossible.

**Scope.** The starting Type I mark already gives a solution. Complete Type II failure is neither asserted nor assumed for the constructed primes. This retires the proposed bounded repair based just on the missing prime and the starting mark. A transfer using global failure elsewhere, unbounded replacement factors, or a different dependence on the row remains open.

**Source check, December 12 Chicago.** Compared [Dahan's linear divisibility test](https://github.com/Benjamin-Dahan/Conjecture-Erdos-Straus/blob/4f95205fcdc13e2dfe03601e460ffb5ef816584e/papers/2608.24035v2_sieve_dimension_depth.tex#L469-L491) and [Pasky's project](https://github.com/pasky/erdos-straus/tree/5ac2b318075612a3163cf7a7c0529281619fdb9a). The targeted refresh also covered [arXiv](https://arxiv.org/abs/2611.14167v2), [Lean](https://github.com/Adeel-19U/erdos-straus-lean/tree/9d2fe44b53c12ea873405bd09d04607cc163ca8a), [AI work](https://github.com/whyqwqwhy/erdos-straus-mathkg-swarm/tree/48961cb5a6ebb42b15e51bd3bd1a53fe6696c54d), [notebooks](https://github.com/Tne-max/erdos-straus-solver/tree/8184c788e52f606e793a742729b0d5e74fca3420) and [OpenAI math PR 8](https://github.com/openai/math/pull/8). I found no prior uniform shifted replacement result there. No external code or conditional hypothesis was imported.
