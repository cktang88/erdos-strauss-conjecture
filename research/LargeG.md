# What the general residue family does at a large supplied prime

[External enumeration](https://github.com/Adeel-19U/erdos-straus-lean/blob/104d1d86c80fabe5644eb4b34c292431d59daa9e/optimality/Optimality/GTable.lean) · [General theorem](https://github.com/Adeel-19U/erdos-straus-lean/blob/104d1d86c80fabe5644eb4b34c292431d59daa9e/optimality/Optimality/GGeneral.lean) · [Independent review](reviews/LargeG.md)

This paper specialization of a December 12 update now has a [Lean proof and sharper index restrictions](GIndex.md). Suppose $p\equiv1\pmod{24}$, $t>0$, $t\equiv3\pmod4$, and the prime $q>6t$ divides $K=(pt+1)/4$. In Adeel's family $G_q$ choose $k\mid6$, $a\mid k$, $b=kq/a$ and $e\mid a+b$ with $e\equiv-1\pmod{4k}$. The allowed residues for $p$ are $-e$ and $-e^{-1}$ modulo $q$.

**Exactly the choices $e=t$ in the inverse orientation survive.** In particular the test becomes
$$
t\equiv-1\pmod{4k},\qquad t\mid a+(k/a)q.
$$
Indeed the inverse orientation gives $e\equiv t\pmod{4q}$, since both are 3 modulo 4. If $e>t$ then $e>4q$. Since $e\le a+(k/a)q$, the only possible choice is $k=6,a=1$. Its sole divisor above $4q$ is $6q+1$ itself, forcing $t=2q+1$, a contradiction. The converse follows by choosing $e=t$.

For the direct orientation, put $L=(a+b)/e$. Since $e\ge4k-1$ and $a+b\le k+kq$, we have $0<L<q$. Now $et\equiv1\pmod q$ gives $L\equiv at\pmod q$. Since $at<q$ we get $L=at$. This forces $a\mid b$, hence $a=1$ since $k$ is squarefree and $q>6$. But then $et=1+kq$, impossible modulo 4.

For the surviving choices $4k\mid pt+1$, so $kq\mid K$ and $a,b$ are actual opposite divisors. The case $a=1$ gives a [unit hit](One.md). In the remaining search only five pairs $(k,a)$ survive
$$
(2,2),\quad (3,3),\quad (6,2),\quad(6,3),\quad(6,6).
$$
There is a convenient test on the smaller cofactor $d=K/(kq)$. Since $K=dab$ and $4K\equiv1\pmod t$, [Unitary.root_iff](../ESC/Unitary.lean) gives $t\mid4da^2+1$ exactly when $t\mid a+b$. No uniform supply of such a cofactor has been proved.

On a [marked progression](Avoid.md), write $pt_0+1=4\ell m_0$, $t=t_0+4\ell j$ and $m_0+pj=qh$, with $\ell$ prime at least 11. Thus $d=\ell h/k$ and $k\mid h$ when the mod-$4k$ test holds. Let $x_0$ be the least positive residue of $-p$ modulo $4\ell$, and $c=(x_0t_0-1)/(4\ell)$. The exact remaining condition is
$$
a^2 h=k(c+x_0 j+t i)\quad\text{for some }i\ge0.
$$
In fact $s=(4da^2+1)/t$ is integral precisely when the target holds. Then $st\equiv1\pmod{4\ell}$ and $pt\equiv-1\pmod{4\ell}$ give $s=x_0+4\ell i$. Expanding gives the displayed equation, reversible by multiplication. In particular $a^2h\ge k(c+x_0j)$. This is a size and residue condition on the complementary factor. It explains why choosing a large prime on its own is insufficient.
